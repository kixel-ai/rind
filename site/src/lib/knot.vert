#version 300 es
precision highp float;

uniform float phase;
uniform ivec2 grid;
uniform bool spine;
uniform vec2 pattern;
out vec3 normal;
out float shade;
out vec2 skin;

// Closed cubic B-spline traced in the poster's pixel coordinates. Positive
// depth brings the strand towards us at alternating crossings.
const vec3 path[] = vec3[](
	vec3(119,1200,5), vec3(140,980,235), vec3(290,700,300), vec3(510,485,65),
	vec3(775,340,-245), vec3(1000,450,-340), vec3(1165,660,-240), vec3(1145,920,-35),
	vec3(955,1080,170), vec3(665,1015,260), vec3(423,903,30), vec3(230,710,-266),
	vec3(112,470,-315), vec3(157,210,-255), vec3(376,95,-80), vec3(647,165,202),
	vec3(824,361,358), vec3(810,647,185), vec3(662,888,-270), vec3(441,1090,-380),
	vec3(176,1225,-265)
);
const int count = path.length();
const float tau = 6.283185307;

mat2 turn(float angle) {
	return mat2(cos(angle), sin(angle), -sin(angle), cos(angle));
}

void main() {
	// Sweep a circular cross section along
	// the spline and each thorn around a moving radius of the strand.
	int stride = grid.y + 1;
	float u = float(gl_VertexID / stride) / float(grid.x);
	float v = float(gl_VertexID % stride) / float(grid.y);
	float t = u;
	float angle = v;
	if (spine) {
		t = float(gl_InstanceID) / pattern.x + phase;
		angle = float(gl_InstanceID) * pattern.y / pattern.x;
	}
	float s = fract(t) * float(count);
	int i = int(s);
	float f = fract(s);
	vec3 a = path[(i + count - 1) % count];
	vec3 b = path[i];
	vec3 c = path[(i + 1) % count];
	vec3 d = path[(i + 2) % count];
	vec3 p = (a + 4.0*b + c) / 6.0;
	vec3 q = (c - a) / 2.0;
	vec3 r = (a - 2.0*b + c) / 2.0;
	vec3 w = (d - a + 3.0*(b - c)) / 6.0;
	vec3 center = p + f*(q + f*(r + f*w));
	vec3 tangent = normalize(q + f*(2.0*r + 3.0*f*w));
	vec3 side = normalize(vec3(-tangent.y, tangent.x, 0));
	vec3 radial = cos(tau*angle)*side + sin(tau*angle)*cross(tangent, side);
	vec3 pos = center + 139.0 * radial;
	normal = radial;
	skin = vec2(t - phase, angle);

	// Approximate ambient occlusion by the solid angle subtended by nearby
	// stretches of the vine. A front loop casts shade on the one behind it.
	float occlusion = 0.0;
	for (int j = 0; j < count; ++j) {
		vec3 other = (path[(j + count - 1) % count] + 4.0*path[j] + path[(j + 1) % count]) / 6.0;
		vec3 delta = other - pos;
		float inv = inversesqrt(dot(delta, delta));
		occlusion += max(0.0, dot(radial, delta)*inv) * 18000.0*inv*inv;
	}
	shade = exp(-0.72 * occlusion);
	if (spine) {
		// Flare the base into the skin and hook the tip in the direction of travel.
		vec3 rim = cos(tau*v)*tangent + sin(tau*v)*cross(radial, tangent);
		pos += radial * (98.0*u - 9.0) + tangent * (32.0*u*u) + rim * (1.0-u)*(35.0-11.0*u);
		normal = normalize(rim + radial * (0.47 - 0.225*u - 0.65*u*dot(rim, tangent)));
		shade *= 0.56 + 0.44*u;
	}

	pos -= vec3(634, 677, 0);
	mat2 yaw = turn(0.19 * sin(tau*phase));
	mat2 pitch = turn(0.13 * sin(2.0*tau*phase));
	pos.xz = yaw * pos.xz;
	pos.yz = pitch * pos.yz;
	normal.xz = yaw * normal.xz;
	normal.yz = pitch * normal.yz;
	gl_Position = vec4(pos * vec3(1,-1,-1) / 806.0, 1);
}
