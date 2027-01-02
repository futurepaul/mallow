// Runs Mallow-compiled SPIR-V (or Naga-translated WGSL -> SPIR-V) compute kernels
// on Vulkan 1.4 through libvulkan.so.1.
// Usage: host_vulkan <spv_dir> <num_frames> <ulp_nudge:0|1> <hashes.txt> [frames.rgba]
#define VK_NO_PROTOTYPES
#include <vulkan/vulkan.h>
#include "scene.h"
#include <dlfcn.h>

#define OK(call) MUST((call) == VK_SUCCESS)
#define FUNCTIONS(F) \
    F(CreateInstance) F(EnumeratePhysicalDevices) F(GetPhysicalDeviceProperties) \
    F(GetPhysicalDeviceQueueFamilyProperties) F(GetPhysicalDeviceMemoryProperties) F(CreateDevice) \
    F(GetDeviceQueue) F(CreateBuffer) F(GetBufferMemoryRequirements) F(AllocateMemory) F(BindBufferMemory) \
    F(MapMemory) F(CreateDescriptorSetLayout) F(CreateDescriptorPool) F(AllocateDescriptorSets) \
    F(UpdateDescriptorSets) F(CreateShaderModule) F(CreatePipelineLayout) F(CreateComputePipelines) \
    F(CreateCommandPool) F(AllocateCommandBuffers) F(BeginCommandBuffer) F(CmdBindPipeline) \
    F(CmdBindDescriptorSets) F(CmdDispatch) F(CmdPipelineBarrier) F(EndCommandBuffer) F(QueueSubmit) \
    F(QueueWaitIdle)
#define DECLARE(f) static PFN_vk##f f;
FUNCTIONS(DECLARE)

typedef struct { VkBuffer buf; void *ptr; size_t size; } Buf;
typedef struct { VkPipeline pipe; VkPipelineLayout layout; VkDescriptorSet set; } Pipe;

static VkDevice dev;
static VkPhysicalDeviceMemoryProperties mp;

static Buf make_buf(size_t bytes, VkBufferUsageFlags usage) {
    Buf b = {0}; b.size = bytes;
    VkBufferCreateInfo bci = { .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = bytes, .usage = usage };
    OK(CreateBuffer(dev, &bci, NULL, &b.buf));
    VkMemoryRequirements mr;
    GetBufferMemoryRequirements(dev, b.buf, &mr);
    VkMemoryPropertyFlags mapped = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    VkMemoryPropertyFlags wants[2] = { mapped | VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, mapped };
    uint32_t mt = mp.memoryTypeCount;
    for (int w = 0; w < 2 && mt == mp.memoryTypeCount; ++w)
        for (mt = 0; mt < mp.memoryTypeCount; ++mt)
            if ((mr.memoryTypeBits >> mt & 1) && (mp.memoryTypes[mt].propertyFlags & wants[w]) == wants[w]) break;
    MUST(mt < mp.memoryTypeCount);
    VkMemoryAllocateInfo mai = { .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = mr.size, .memoryTypeIndex = mt };
    VkDeviceMemory mem;
    OK(AllocateMemory(dev, &mai, NULL, &mem));
    OK(BindBufferMemory(dev, b.buf, mem, 0));
    OK(MapMemory(dev, mem, 0, VK_WHOLE_SIZE, 0, &b.ptr));
    return b;
}

static Pipe make_pipe(const char *spv_path, const char *entry, uint32_t n_storage,
                      const VkDescriptorBufferInfo *storage_infos, const VkDescriptorBufferInfo *ubo_info) {
    uint32_t total = n_storage + 1;
    VkDescriptorSetLayoutBinding bindings[4];
    for (uint32_t i = 0; i < n_storage; ++i)
        bindings[i] = (VkDescriptorSetLayoutBinding){ i, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL };
    bindings[n_storage] = (VkDescriptorSetLayoutBinding){ n_storage, VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL };

    VkDescriptorSetLayoutCreateInfo slci = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = total, .pBindings = bindings };
    VkDescriptorSetLayout sl;
    OK(CreateDescriptorSetLayout(dev, &slci, NULL, &sl));

    VkDescriptorPoolSize ps[2] = { { VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, n_storage }, { VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER, 1 } };
    VkDescriptorPoolCreateInfo dpci = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = 1, .poolSizeCount = 2, .pPoolSizes = ps };
    VkDescriptorPool dp;
    OK(CreateDescriptorPool(dev, &dpci, NULL, &dp));

    Pipe p = {0};
    VkDescriptorSetAllocateInfo dsai = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, .descriptorPool = dp, .descriptorSetCount = 1, .pSetLayouts = &sl };
    OK(AllocateDescriptorSets(dev, &dsai, &p.set));

    for (uint32_t i = 0; i < n_storage; ++i) {
        VkWriteDescriptorSet w = { .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = p.set,
            .dstBinding = i, .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &storage_infos[i] };
        UpdateDescriptorSets(dev, 1, &w, 0, NULL);
    }
    VkWriteDescriptorSet wu = { .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = p.set,
        .dstBinding = n_storage, .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER, .pBufferInfo = ubo_info };
    UpdateDescriptorSets(dev, 1, &wu, 0, NULL);

    VkPipelineLayoutCreateInfo plci = { .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = 1, .pSetLayouts = &sl };
    OK(CreatePipelineLayout(dev, &plci, NULL, &p.layout));

    size_t sz;
    uint8_t *code = rt_read_file(spv_path, &sz);
    VkShaderModuleCreateInfo smci = { .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = sz, .pCode = (const uint32_t *)code };
    VkShaderModule sm;
    OK(CreateShaderModule(dev, &smci, NULL, &sm));
    VkComputePipelineCreateInfo cpci = { .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, .layout = p.layout,
        .stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = sm, .pName = entry } };
    OK(CreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &p.pipe));
    free(code);
    return p;
}

static void mem_barrier(VkCommandBuffer cb, VkPipelineStageFlags dst_stage, VkAccessFlags dst_access) {
    VkMemoryBarrier b = { .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER, .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT, .dstAccessMask = dst_access };
    CmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, dst_stage, 0, 1, &b, 0, NULL, 0, NULL);
}

int main(int argc, char **argv) {
    MUST(argc >= 5);
    const char *dir = argv[1];
    uint32_t num_frames = (uint32_t)strtoul(argv[2], NULL, 10);
    int ulp_nudge = atoi(argv[3]);
    FILE *hf = fopen(argv[4], "w");
    MUST(hf != NULL);
    FILE *rf = (argc >= 6 && argv[5][0]) ? fopen(argv[5], "wb") : NULL;
    if (argc >= 6 && argv[5][0]) MUST(rf != NULL);

    void *lib = dlopen("libvulkan.so.1", RTLD_NOW | RTLD_LOCAL);
    MUST(lib != NULL);
#define LOAD(f) *(void **)&f = dlsym(lib, "vk" #f); MUST(f != NULL);
    FUNCTIONS(LOAD)

    VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_4 };
    VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app };
    VkInstance inst;
    OK(CreateInstance(&ici, NULL, &inst));

    VkPhysicalDevice list[16], gpu = VK_NULL_HANDLE;
    uint32_t count = 16;
    OK(EnumeratePhysicalDevices(inst, &count, list));
    VkPhysicalDeviceProperties props;
    for (uint32_t i = 0; i < count && !gpu; ++i) {
        GetPhysicalDeviceProperties(list[i], &props);
        if (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) gpu = list[i];
    }
    MUST(gpu != VK_NULL_HANDLE);
    GetPhysicalDeviceMemoryProperties(gpu, &mp);

    VkQueueFamilyProperties qf[64];
    uint32_t fam = 0; count = 64;
    GetPhysicalDeviceQueueFamilyProperties(gpu, &count, qf);
    while (fam < count && !(qf[fam].queueFlags & VK_QUEUE_COMPUTE_BIT)) ++fam;
    MUST(fam < count);

    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = { .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = fam, .queueCount = 1, .pQueuePriorities = &prio };
    VkDeviceCreateInfo dci = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci };
    OK(CreateDevice(gpu, &dci, NULL, &dev));
    VkQueue queue;
    GetDeviceQueue(dev, fam, 0, &queue);

    // Storage buffers
    Buf b_sph = make_buf(RT_NUM_SPHERES * RT_SPHERE_FLOATS * 4, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT);
    Buf b_u2f = make_buf(RT_U2F_LEN * 4, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT);
    Buf b_hits = make_buf((size_t)RT_PIXELS * RT_HIT_FLOATS * 4, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT);
    Buf b_fb = make_buf((size_t)RT_PIXELS * 4, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT);

    rt_init_spheres((float *)b_sph.ptr, ulp_nudge);
    rt_init_u2f((float *)b_u2f.ptr);

    // Uniform scalar parameter blocks
    float nz = rt_neg_zero();
    Buf u_phys = make_buf(16, VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT);
    memcpy(u_phys.ptr, &nz, 4);

    struct { uint32_t w, h; float wf, hf, nz; } prim_u = { RT_WIDTH, RT_HEIGHT, (float)RT_WIDTH, (float)RT_HEIGHT, nz };
    Buf u_prim = make_buf(32, VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT);
    memcpy(u_prim.ptr, &prim_u, sizeof(prim_u));

    struct { uint32_t total_px; float nz; } refl_u = { RT_PIXELS, nz };
    Buf u_refl = make_buf(16, VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT);
    memcpy(u_refl.ptr, &refl_u, sizeof(refl_u));

    uint32_t total_px = RT_PIXELS;
    Buf u_pack = make_buf(16, VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT);
    memcpy(u_pack.ptr, &total_px, 4);

    VkDescriptorBufferInfo di_sph = { b_sph.buf, 0, b_sph.size };
    VkDescriptorBufferInfo di_u2f = { b_u2f.buf, 0, b_u2f.size };
    VkDescriptorBufferInfo di_hits = { b_hits.buf, 0, b_hits.size };
    VkDescriptorBufferInfo di_fb = { b_fb.buf, 0, b_fb.size };

    VkDescriptorBufferInfo du_phys = { u_phys.buf, 0, u_phys.size };
    VkDescriptorBufferInfo du_prim = { u_prim.buf, 0, u_prim.size };
    VkDescriptorBufferInfo du_refl = { u_refl.buf, 0, u_refl.size };
    VkDescriptorBufferInfo du_pack = { u_pack.buf, 0, u_pack.size };

    char p_phys[4096], p_prim[4096], p_refl[4096], p_pack[4096];
    snprintf(p_phys, sizeof(p_phys), "%s/physics.spv", dir);
    snprintf(p_prim, sizeof(p_prim), "%s/rt_primary.spv", dir);
    snprintf(p_refl, sizeof(p_refl), "%s/rt_reflect.spv", dir);
    snprintf(p_pack, sizeof(p_pack), "%s/rt_pack.spv", dir);

    VkDescriptorBufferInfo s_phys[1] = { di_sph };
    VkDescriptorBufferInfo s_prim[3] = { di_hits, di_sph, di_u2f };
    VkDescriptorBufferInfo s_refl[3] = { di_hits, di_sph, di_u2f };
    VkDescriptorBufferInfo s_pack[3] = { di_fb, di_hits, di_u2f };

    Pipe pipe_phys = make_pipe(p_phys, "physics_step_gpu", 1, s_phys, &du_phys);
    Pipe pipe_prim = make_pipe(p_prim, "rt_primary_gpu", 3, s_prim, &du_prim);
    Pipe pipe_refl = make_pipe(p_refl, "rt_reflect_gpu", 3, s_refl, &du_refl);
    Pipe pipe_pack = make_pipe(p_pack, "rt_pack_gpu", 3, s_pack, &du_pack);

    VkCommandPoolCreateInfo cpi = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = fam };
    VkCommandPool cp;
    OK(CreateCommandPool(dev, &cpi, NULL, &cp));
    VkCommandBufferAllocateInfo cbai = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = cp, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1 };
    VkCommandBuffer cb;
    OK(AllocateCommandBuffers(dev, &cbai, &cb));

    uint32_t grid_px = (RT_PIXELS + 255u) / 256u;
    Sha256 all_sha;
    sha256_init(&all_sha);

    for (uint32_t fr = 0; fr < num_frames; ++fr) {
        VkCommandBufferBeginInfo bi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT };
        OK(BeginCommandBuffer(cb, &bi));
        if (fr > 0) {
            CmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_phys.pipe);
            CmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_phys.layout, 0, 1, &pipe_phys.set, 0, NULL);
            for (uint32_t s = 0; s < RT_SUBSTEPS; ++s) {
                CmdDispatch(cb, 1, 1, 1);
                mem_barrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);
            }
        }
        CmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_prim.pipe);
        CmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_prim.layout, 0, 1, &pipe_prim.set, 0, NULL);
        CmdDispatch(cb, grid_px, 1, 1);
        mem_barrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);

        CmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_refl.pipe);
        CmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_refl.layout, 0, 1, &pipe_refl.set, 0, NULL);
        CmdDispatch(cb, grid_px, 1, 1);
        mem_barrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);

        CmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_pack.pipe);
        CmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe_pack.layout, 0, 1, &pipe_pack.set, 0, NULL);
        CmdDispatch(cb, grid_px, 1, 1);
        mem_barrier(cb, VK_PIPELINE_STAGE_HOST_BIT, VK_ACCESS_HOST_READ_BIT);

        OK(EndCommandBuffer(cb));
        VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cb };
        OK(QueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
        OK(QueueWaitIdle(queue));

        char fhex[65], phex[65];
        sha256_bytes_hex(b_fb.ptr, (size_t)RT_PIXELS * 4, fhex);
        sha256_bytes_hex(b_sph.ptr, RT_NUM_SPHERES * RT_SPHERE_FLOATS * 4, phex);
        sha256_update(&all_sha, b_fb.ptr, (size_t)RT_PIXELS * 4);
        fprintf(hf, "%03u %s %s\n", fr, fhex, phex);
        if (rf) MUST(fwrite(b_fb.ptr, 4, RT_PIXELS, rf) == RT_PIXELS);
    }

    char all_hex[65];
    sha256_hex(&all_sha, all_hex);
    fprintf(hf, "ALL %s\n", all_hex);
    fprintf(stderr, "Vulkan device: %s (Vulkan %u.%u.%u)\n", props.deviceName,
            VK_API_VERSION_MAJOR(props.apiVersion), VK_API_VERSION_MINOR(props.apiVersion), VK_API_VERSION_PATCH(props.apiVersion));
    fclose(hf);
    if (rf) fclose(rf);
    return 0;
}
