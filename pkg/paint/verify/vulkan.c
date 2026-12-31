// Runs the SPIR-V kernels on Vulkan 1.4, through the loader's ABI only.
#define VK_NO_PROTOTYPES
#include <vulkan/vulkan.h>
#include "host.h"
#include <dlfcn.h>

#define OK(call) MUST((call) == VK_SUCCESS)
#define FUNCTIONS(F)                                                                                             \
    F(CreateInstance) F(EnumeratePhysicalDevices) F(GetPhysicalDeviceProperties)                                 \
    F(GetPhysicalDeviceQueueFamilyProperties) F(GetPhysicalDeviceMemoryProperties) F(CreateDevice)               \
    F(GetDeviceQueue) F(CreateBuffer) F(GetBufferMemoryRequirements) F(AllocateMemory) F(BindBufferMemory)       \
    F(MapMemory) F(CreateDescriptorSetLayout) F(CreateDescriptorPool) F(AllocateDescriptorSets)                  \
    F(UpdateDescriptorSets) F(CreateShaderModule) F(CreatePipelineLayout) F(CreateComputePipelines)              \
    F(CreateCommandPool) F(AllocateCommandBuffers) F(BeginCommandBuffer) F(CmdBindPipeline)                      \
    F(CmdBindDescriptorSets) F(CmdDispatch) F(CmdPipelineBarrier) F(EndCommandBuffer) F(QueueSubmit)             \
    F(QueueWaitIdle)
#define DECLARE(f) static PFN_vk##f f;
FUNCTIONS(DECLARE)

typedef struct { VkBuffer buffer; void *data; } Buffer;
static VkDevice device;
static VkQueue queue;
static VkCommandBuffer commands;
static VkPhysicalDeviceMemoryProperties memory;
static VkPipeline pipelines[OPS];
static VkPipelineLayout layouts[OPS];
static VkDescriptorSet sets[OPS];
static Buffer framebuffer;

// Mapped memory, on the device when the GPU offers that.
static Buffer map_buffer(size_t bytes) {
    Buffer b;
    VkBufferCreateInfo info = { .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
        .size = bytes ? bytes : 4, .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT };
    OK(CreateBuffer(device, &info, NULL, &b.buffer));
    VkMemoryRequirements need;
    GetBufferMemoryRequirements(device, b.buffer, &need);
    VkMemoryPropertyFlags mapped = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    VkMemoryPropertyFlags wants[] = { mapped | VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, mapped };
    uint32_t type = memory.memoryTypeCount;
    for (int w = 0; w < 2 && type == memory.memoryTypeCount; ++w)
        for (type = 0; type < memory.memoryTypeCount; ++type)
            if (need.memoryTypeBits >> type & 1 && (memory.memoryTypes[type].propertyFlags & wants[w]) == wants[w]) break;
    MUST(type < memory.memoryTypeCount);
    VkMemoryAllocateInfo alloc = { .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
        .allocationSize = need.size, .memoryTypeIndex = type };
    VkDeviceMemory mem;
    OK(AllocateMemory(device, &alloc, NULL, &mem));
    OK(BindBufferMemory(device, b.buffer, mem, 0));
    OK(MapMemory(device, mem, 0, VK_WHOLE_SIZE, 0, &b.data));
    return b;
}

static Buffer upload(const void *data, size_t bytes) {
    Buffer b = map_buffer(bytes);
    memcpy(b.data, data, bytes);
    return b;
}

// Bindings follow the parameters: dst, then the image or mask if there is one,
// then the command, whose dynamic offset picks a record.
static void make_pipeline(int op, const char *artifacts, const VkDescriptorBufferInfo *info, uint32_t count) {
    VkDescriptorSetLayoutBinding bindings[3];
    VkDescriptorPoolSize sizes[] = { { VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, count - 1 },
        { VK_DESCRIPTOR_TYPE_STORAGE_BUFFER_DYNAMIC, 1 } };
    for (uint32_t k = 0; k < count; ++k)
        bindings[k] = (VkDescriptorSetLayoutBinding){ k, sizes[k == count - 1].type, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL };
    VkDescriptorSetLayoutCreateInfo set_info = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = count, .pBindings = bindings };
    VkDescriptorSetLayout set_layout;
    OK(CreateDescriptorSetLayout(device, &set_info, NULL, &set_layout));
    VkDescriptorPoolCreateInfo pool_info = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 1, .poolSizeCount = 2, .pPoolSizes = sizes };
    VkDescriptorPool pool;
    OK(CreateDescriptorPool(device, &pool_info, NULL, &pool));
    VkDescriptorSetAllocateInfo alloc = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = pool, .descriptorSetCount = 1, .pSetLayouts = &set_layout };
    OK(AllocateDescriptorSets(device, &alloc, &sets[op]));
    for (uint32_t k = 0; k < count; ++k) {
        VkWriteDescriptorSet write = { .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = sets[op],
            .dstBinding = k, .descriptorCount = 1, .descriptorType = bindings[k].descriptorType, .pBufferInfo = &info[k] };
        UpdateDescriptorSets(device, 1, &write, 0, NULL);
    }
    VkPipelineLayoutCreateInfo layout_info = { .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &set_layout };
    OK(CreatePipelineLayout(device, &layout_info, NULL, &layouts[op]));

    char path[4096], entry[64];
    snprintf(path, sizeof path, "%s/%s_gpu.spv", artifacts, op_names[op]);
    snprintf(entry, sizeof entry, "paint_%s_rgba8_gpu", op_names[op]);
    size_t size;
    uint8_t *code = read_file(path, &size);
    VkShaderModuleCreateInfo module_info = { .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = size, .pCode = (const uint32_t *)code };
    VkShaderModule module;
    OK(CreateShaderModule(device, &module_info, NULL, &module));
    VkComputePipelineCreateInfo info_c = { .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .layout = layouts[op], .stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
            .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = module, .pName = entry } };
    OK(CreateComputePipelines(device, VK_NULL_HANDLE, 1, &info_c, NULL, &pipelines[op]));
    free(code);
}

static const char *target_open(const Scene *s, size_t fb_words, const char *artifacts) {
    static char name[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE + 32];
    void *lib = dlopen("libvulkan.so.1", RTLD_NOW | RTLD_LOCAL);
    MUST(lib);
#define LOAD(f) *(void **)&f = dlsym(lib, "vk" #f); MUST(f);
    FUNCTIONS(LOAD)

    VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_4 };
    VkInstanceCreateInfo instance_info = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app };
    VkInstance instance;
    OK(CreateInstance(&instance_info, NULL, &instance));
    VkPhysicalDevice list[16], gpu = VK_NULL_HANDLE;
    uint32_t count = 16;
    OK(EnumeratePhysicalDevices(instance, &count, list));
    VkPhysicalDeviceProperties props;
    for (uint32_t i = 0; i < count && !gpu; ++i) {
        GetPhysicalDeviceProperties(list[i], &props);
        if (props.apiVersion >= VK_API_VERSION_1_4 && props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) gpu = list[i];
    }
    MUST(gpu);
    MUST(props.limits.minStorageBufferOffsetAlignment <= sizeof(PaintCmd));
    snprintf(name, sizeof name, "%s, Vulkan %u.%u.%u", props.deviceName, VK_API_VERSION_MAJOR(props.apiVersion),
        VK_API_VERSION_MINOR(props.apiVersion), VK_API_VERSION_PATCH(props.apiVersion));
    GetPhysicalDeviceMemoryProperties(gpu, &memory);

    VkQueueFamilyProperties families[64];
    uint32_t family = 0;
    count = 64;
    GetPhysicalDeviceQueueFamilyProperties(gpu, &count, families);
    while (family < count && !(families[family].queueFlags & VK_QUEUE_COMPUTE_BIT)) ++family;
    MUST(family < count);
    float priority = 1;
    VkDeviceQueueCreateInfo queue_info = { .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = family, .queueCount = 1, .pQueuePriorities = &priority };
    VkDeviceCreateInfo device_info = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1, .pQueueCreateInfos = &queue_info };
    OK(CreateDevice(gpu, &device_info, NULL, &device));
    GetDeviceQueue(device, family, 0, &queue);

    framebuffer = map_buffer(fb_words * 4);
    size_t mask_bytes = ((size_t)s->mask_len + 3) / 4 * 4, image_bytes = (size_t)s->image_len * 4;
    Buffer images = upload(s->images, image_bytes), masks = upload(s->masks, mask_bytes);
    Buffer cmds = upload(s->cmds, s->cmd_count * sizeof(PaintCmd));
    VkDescriptorBufferInfo dst = { framebuffer.buffer, CANARIES * 4, (VkDeviceSize)s->width * s->height * 4 };
    VkDescriptorBufferInfo cmd = { cmds.buffer, 0, sizeof(PaintCmd) };
    VkDescriptorBufferInfo image = { images.buffer, 0, image_bytes ? image_bytes : 4 };
    VkDescriptorBufferInfo mask = { masks.buffer, 0, mask_bytes ? mask_bytes : 4 };
    for (int op = 0; op < OPS; ++op) {
        VkDescriptorBufferInfo plain[] = { dst, cmd }, source[] = { dst, op == GLYPH_BLIT ? mask : image, cmd };
        int has_source = op == BLEND_OVER || op == GLYPH_BLIT;
        make_pipeline(op, artifacts, has_source ? source : plain, has_source ? 3 : 2);
    }

    VkCommandPoolCreateInfo pool_info = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = family };
    VkCommandPool pool;
    OK(CreateCommandPool(device, &pool_info, NULL, &pool));
    VkCommandBufferAllocateInfo alloc = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = pool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1 };
    OK(AllocateCommandBuffers(device, &alloc, &commands));
    return name;
}

static void target_write(const uint32_t *fb, size_t words) { memcpy(framebuffer.data, fb, words * 4); }
static void target_read(uint32_t *fb, size_t words) { memcpy(fb, framebuffer.data, words * 4); }

static void barrier(VkPipelineStageFlags stage, VkAccessFlags access) {
    VkMemoryBarrier b = { .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
        .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT, .dstAccessMask = access };
    CmdPipelineBarrier(commands, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, stage, 0, 1, &b, 0, NULL, 0, NULL);
}

static void target_draw(const Scene *s, uint32_t first, uint32_t count) {
    VkCommandBufferBeginInfo begin = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT };
    OK(BeginCommandBuffer(commands, &begin));
    for (uint32_t i = first; i < first + count; ++i) {
        uint32_t op = s->cmds[i].op - 1, at = i * (uint32_t)sizeof(PaintCmd);
        MUST(op < OPS);
        CmdBindPipeline(commands, VK_PIPELINE_BIND_POINT_COMPUTE, pipelines[op]);
        CmdBindDescriptorSets(commands, VK_PIPELINE_BIND_POINT_COMPUTE, layouts[op], 0, 1, &sets[op], 1, &at);
        CmdDispatch(commands, gpu_rows(&s->cmds[i]), 1, 1);
        // The next command reads what this one wrote.
        barrier(VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT);
    }
    barrier(VK_PIPELINE_STAGE_HOST_BIT, VK_ACCESS_HOST_READ_BIT);
    OK(EndCommandBuffer(commands));
    VkSubmitInfo submit = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &commands };
    OK(QueueSubmit(queue, 1, &submit, VK_NULL_HANDLE));
    OK(QueueWaitIdle(queue));
}
