// Mallow — Standard WebGPU Compute 3D Raytracer (WGSL)
// Validated on both Chrome WebGPU (Tint) and native wgpu-native v29 (Naga / Vulkan).

struct Params {
    width: u32,
    height: u32,
    tick: u32,
    flags: u32,
    cam_x: f32,
    cam_y: f32,
    cam_z: f32,
    yaw: f32,
    pitch: f32,
    fov: f32,
    _p0: f32,
    _p1: f32,
};

@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read_write> fb: array<u32>;

struct Sphere {
    center: vec3<f32>,
    radius: f32,
    albedo: vec3<f32>,
    refl: f32,
    shininess: f32,
    metallic: f32,
    _pad0: f32,
    _pad1: f32,
};

struct HitInfo {
    t: f32,
    kind: u32,       // 0 = miss/sky, 1 = sphere, 2 = floor
    sphere_idx: u32,
};

const MAX_DIST: f32 = 120.0;
const EPS: f32 = 0.0015;
const FLOOR_Y: f32 = -1.0;
const NUM_SPHERES: u32 = 6u;
const TWO_PI: f32 = 6.28318530718;

fn sun_dir() -> vec3<f32> {
    // Matches Mallow Q16 sun vector (36093, 47249, -27562) normalized
    return normalize(vec3<f32>(0.5507, 0.7210, -0.4206));
}

fn build_scene(tick: u32) -> array<Sphere, 6> {
    let t = f32(tick) * (TWO_PI / 256.0);
    let a0 = t;
    let a1 = t + TWO_PI / 3.0;
    let a2 = t + (2.0 * TWO_PI) / 3.0;
    let a_sat1 = t * 1.45 + 0.55;
    let a_sat2 = -t * 1.15 + 2.35;

    let bob0 = sin(t * 2.0) * 0.09;
    let bob1 = sin(t * 3.0) * 0.11;
    let bob2 = cos(t * 2.0) * 0.11;
    let bob3 = sin(t * 2.0 + 1.0) * 0.11;
    let bob4 = sin(a_sat1 * 2.0) * 0.24;
    let bob5 = cos(a_sat2 * 2.0) * 0.20;

    var spheres: array<Sphere, 6>;

    // 0: Central Chrome metallic hero sphere
    spheres[0] = Sphere(
        vec3<f32>(0.0, 0.24 + bob0, 0.0),
        1.15,
        vec3<f32>(0.88, 0.92, 0.98),
        0.84,
        140.0,
        0.92,
        0.0,
        0.0
    );

    // 1: Orbiting Ruby crimson glossy sphere
    spheres[1] = Sphere(
        vec3<f32>(cos(a0) * 2.20, -0.24 + bob1, sin(a0) * 2.20),
        0.70,
        vec3<f32>(0.92, 0.14, 0.24),
        0.42,
        76.0,
        0.18,
        0.0,
        0.0
    );

    // 2: Orbiting Emerald teal glossy sphere
    spheres[2] = Sphere(
        vec3<f32>(cos(a1) * 2.20, -0.24 + bob2, sin(a1) * 2.20),
        0.70,
        vec3<f32>(0.10, 0.84, 0.56),
        0.42,
        76.0,
        0.18,
        0.0,
        0.0
    );

    // 3: Orbiting Warm Gold metallic sphere
    spheres[3] = Sphere(
        vec3<f32>(cos(a2) * 2.20, -0.24 + bob3, sin(a2) * 2.20),
        0.70,
        vec3<f32>(0.98, 0.75, 0.18),
        0.66,
        104.0,
        0.82,
        0.0,
        0.0
    );

    // 4: High-orbit Cobalt sapphire satellite sphere
    spheres[4] = Sphere(
        vec3<f32>(cos(a_sat1) * 2.75, 1.08 + bob4, sin(a_sat1) * 2.75),
        0.42,
        vec3<f32>(0.22, 0.46, 0.98),
        0.56,
        92.0,
        0.35,
        0.0,
        0.0
    );

    // 5: Counter-orbiting Obsidian volcanic-glass sphere
    spheres[5] = Sphere(
        vec3<f32>(cos(a_sat2) * 2.85, 0.56 + bob5, sin(a_sat2) * 2.85),
        0.48,
        vec3<f32>(0.09, 0.10, 0.15),
        0.74,
        160.0,
        0.65,
        0.0,
        0.0
    );

    return spheres;
}

fn intersect_sphere(ro: vec3<f32>, rd: vec3<f32>, center: vec3<f32>, radius: f32) -> f32 {
    let oc = ro - center;
    let b = dot(oc, rd);
    let c = dot(oc, oc) - radius * radius;
    let disc = b * b - c;
    if (disc < 0.0) {
        return -1.0;
    }
    let root = sqrt(disc);
    let t0 = -b - root;
    if (t0 > EPS) {
        return t0;
    }
    let t1 = -b + root;
    if (t1 > EPS) {
        return t1;
    }
    return -1.0;
}

fn trace_scene(ro: vec3<f32>, rd: vec3<f32>, spheres: array<Sphere, 6>) -> HitInfo {
    var best = HitInfo(MAX_DIST, 0u, 0u);

    for (var i: u32 = 0u; i < NUM_SPHERES; i = i + 1u) {
        let s = spheres[i];
        let t = intersect_sphere(ro, rd, s.center, s.radius);
        if (t > EPS && t < best.t) {
            best.t = t;
            best.kind = 1u;
            best.sphere_idx = i;
        }
    }

    // Infinite ground plane at y = FLOOR_Y
    if (rd.y < -0.0005 && ro.y > FLOOR_Y) {
        let t_floor = (FLOOR_Y - ro.y) / rd.y;
        if (t_floor > EPS && t_floor < best.t) {
            best.t = t_floor;
            best.kind = 2u;
        }
    }

    return best;
}

fn in_shadow(ro: vec3<f32>, ldir: vec3<f32>, spheres: array<Sphere, 6>) -> bool {
    for (var i: u32 = 0u; i < NUM_SPHERES; i = i + 1u) {
        let s = spheres[i];
        let t = intersect_sphere(ro, ldir, s.center, s.radius);
        if (t > EPS) {
            return true;
        }
    }
    return false;
}

fn sky_color(rd: vec3<f32>, ldir: vec3<f32>) -> vec3<f32> {
    let elev = clamp(rd.y, 0.0, 1.0);
    // Warm sunset-twilight horizon -> rich cobalt twilight -> deep indigo zenith (linear space)
    let horizon = vec3<f32>(0.68, 0.42, 0.28);
    let mid_sky = vec3<f32>(0.10, 0.22, 0.52);
    let zenith = vec3<f32>(0.015, 0.042, 0.15);

    let low_blend = smoothstep(0.0, 0.26, elev);
    let high_blend = smoothstep(0.20, 0.90, elev);
    var col = mix(horizon, mid_sky, low_blend);
    col = mix(col, zenith, high_blend);

    // Subtle twilight horizon band glow toward the sun
    let sun_align = max(dot(rd, ldir), 0.0);
    let halo = pow(sun_align, 18.0) * vec3<f32>(0.75, 0.48, 0.26);
    let tight_glow = pow(sun_align, 180.0) * vec3<f32>(1.15, 0.95, 0.68);
    let disc = smoothstep(0.9986, 0.9994, sun_align) * vec3<f32>(2.4, 2.1, 1.65);

    return col + halo + tight_glow + disc;
}

fn filtered_checker(p: vec2<f32>, dist: f32) -> vec3<f32> {
    // Analytical box-filtered anti-aliased checkerboard to eliminate horizon moire
    let fw = clamp(dist * 0.014, 0.002, 0.45);
    let p0 = p - vec2<f32>(fw * 0.5);
    let p1 = p + vec2<f32>(fw * 0.5);

    // Exact antiderivative of unit-period square wave: F(x) = floor(x/2) + max(2*fract(x/2) - 1, 0)
    let i0 = floor(p0 * 0.5) + max(fract(p0 * 0.5) * 2.0 - vec2<f32>(1.0), vec2<f32>(0.0));
    let i1 = floor(p1 * 0.5) + max(fract(p1 * 0.5) * 2.0 - vec2<f32>(1.0), vec2<f32>(0.0));
    let area = clamp((i1 - i0) / fw, vec2<f32>(0.0), vec2<f32>(1.0));
    let checker = area.x + area.y - 2.0 * area.x * area.y;

    // Linear-space albedos matching Mallow's warm ivory & deep slate tiles
    let light_tile = vec3<f32>(0.80, 0.74, 0.64);
    let dark_tile = vec3<f32>(0.025, 0.040, 0.075);
    return mix(dark_tile, light_tile, clamp(checker, 0.0, 1.0));
}

fn pack_rgba8(linear_col: vec3<f32>) -> u32 {
    // Gentle ACES-like filmic curve + sRGB gamma encoding
    let x = max(linear_col, vec3<f32>(0.0));
    let mapped = (x * (2.51 * x + 0.03)) / (x * (2.43 * x + 0.59) + 0.14);
    let srgb = pow(clamp(mapped, vec3<f32>(0.0), vec3<f32>(1.0)), vec3<f32>(1.0 / 2.2));
    let r = u32(clamp(srgb.r * 255.0 + 0.5, 0.0, 255.0));
    let g = u32(clamp(srgb.g * 255.0 + 0.5, 0.0, 255.0));
    let b = u32(clamp(srgb.b * 255.0 + 0.5, 0.0, 255.0));
    return r | (g << 8u) | (b << 16u) | (255u << 24u);
}

@compute @workgroup_size(16, 16, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    if (gid.x >= params.width || gid.y >= params.height) {
        return;
    }

    let spheres = build_scene(params.tick);
    let ldir = sun_dir();

    // Camera basis from yaw & pitch (+Z forward, +X right, +Y up)
    let cy = cos(params.yaw);
    let sy = sin(params.yaw);
    let cp = cos(params.pitch);
    let sp = sin(params.pitch);

    let forward = normalize(vec3<f32>(sy * cp, sp, cy * cp));
    let world_up = vec3<f32>(0.0, 1.0, 0.0);
    let right = normalize(cross(world_up, forward));
    let cam_up = normalize(cross(forward, right));

    let fov_deg = select(params.fov, 55.0, params.fov <= 1.0);
    let tan_half_fov = tan(fov_deg * 0.5 * (3.14159265 / 180.0));
    let aspect = f32(params.width) / f32(params.height);

    let u = ((f32(gid.x) + 0.5) / f32(params.width)) * 2.0 - 1.0;
    let v = 1.0 - ((f32(gid.y) + 0.5) / f32(params.height)) * 2.0;

    var ro = vec3<f32>(params.cam_x, params.cam_y, params.cam_z);
    var rd = normalize(forward + right * (u * aspect * tan_half_fov) + cam_up * (v * tan_half_fov));

    var accum = vec3<f32>(0.0);
    var throughput = vec3<f32>(1.0);

    // Primary ray + 2 iterative mirror reflection bounces (3 total trace steps)
    for (var bounce: u32 = 0u; bounce < 3u; bounce = bounce + 1u) {
        let hit = trace_scene(ro, rd, spheres);
        if (hit.kind == 0u) {
            accum = accum + throughput * sky_color(rd, ldir);
            break;
        }

        let hit_pos = ro + rd * hit.t;
        var normal = vec3<f32>(0.0, 1.0, 0.0);
        var albedo = vec3<f32>(0.8);
        var base_refl: f32 = 0.25;
        var shininess: f32 = 48.0;
        var metallic: f32 = 0.0;

        if (hit.kind == 1u) {
            let s = spheres[hit.sphere_idx];
            normal = normalize(hit_pos - s.center);
            albedo = s.albedo;
            base_refl = s.refl;
            shininess = s.shininess;
            metallic = s.metallic;
        } else {
            normal = vec3<f32>(0.0, 1.0, 0.0);
            albedo = filtered_checker(hit_pos.xz, hit.t);
            base_refl = 0.26;
            shininess = 32.0;
            metallic = 0.05;
        }

        let view_dir = -rd;
        let ndotv = max(dot(normal, view_dir), 0.0);

        // Schlick Fresnel term + rim lighting
        let fresnel_pow = pow(1.0 - ndotv, 5.0);
        let refl_eff = clamp(base_refl + (1.0 - base_refl) * 0.45 * fresnel_pow, 0.0, 0.95);

        // Hemisphere ambient lighting (warm ground bounce + cool twilight sky, linear space)
        let hemi = normal.y * 0.5 + 0.5;
        let ambient = mix(vec3<f32>(0.035, 0.032, 0.045), vec3<f32>(0.09, 0.13, 0.22), hemi);
        var local_col = albedo * ambient;

        // Shadow ray test toward directional sun across all spheres
        let shadow_origin = hit_pos + normal * EPS * 2.0;
        let shadowed = in_shadow(shadow_origin, ldir, spheres);

        if (!shadowed) {
            let ndotl = max(dot(normal, ldir), 0.0);
            if (ndotl > 0.0) {
                let sun_col = vec3<f32>(1.15, 1.04, 0.90);
                let diffuse_scale = 1.0 - metallic * 0.55;
                local_col = local_col + albedo * sun_col * (ndotl * 0.92 * diffuse_scale);

                // Blinn-Phong specular highlight
                let half_vec = normalize(ldir + view_dir);
                let ndoth = max(dot(normal, half_vec), 0.0);
                let spec_intensity = pow(ndoth, shininess);
                let spec_tint = mix(vec3<f32>(1.0, 0.97, 0.92), albedo, metallic);
                local_col = local_col + spec_tint * sun_col * (spec_intensity * 1.15);
            }
        }

        // Subtle atmospheric Fresnel rim light on spheres
        if (hit.kind == 1u) {
            let rim = pow(1.0 - ndotv, 3.2) * (0.35 + 0.65 * hemi);
            local_col = local_col + vec3<f32>(0.32, 0.46, 0.72) * rim * 0.42;
        }

        // Horizon distance fog on ground plane
        if (hit.kind == 2u) {
            let fog_t = 1.0 - exp(-max(hit.t - 3.5, 0.0) * 0.055);
            let fog_col = sky_color(normalize(vec3<f32>(rd.x, 0.02, rd.z)), ldir);
            local_col = mix(local_col, fog_col, clamp(fog_t, 0.0, 0.96));
        }

        let is_last = (bounce == 2u);
        let local_weight = select(1.0 - refl_eff, 1.0, is_last);
        accum = accum + throughput * local_col * local_weight;

        if (is_last || refl_eff < 0.02) {
            break;
        }

        // Tint metallic reflections slightly with surface albedo
        let refl_tint = mix(vec3<f32>(1.0), albedo, metallic * 0.65);
        throughput = throughput * refl_tint * refl_eff;

        ro = shadow_origin;
        rd = normalize(reflect(rd, normal));
    }

    let idx = gid.y * params.width + gid.x;
    fb[idx] = pack_rgba8(accum);
}
