#version 300 es
precision highp float;

in vec3 normal;
in float shade;
in vec2 skin;
uniform bool spine;
uniform vec2 pattern;
out vec4 color;

void main() {
	vec3 n = normalize(normal);
	float diffuse = dot(n, normalize(vec3(-0.52, -0.8, 0.53)));
	float light = smoothstep(-0.95, 1.1, diffuse) * shade;
	vec3 green = mix(vec3(0.015, 0.17, 0.115), vec3(0.41, 0.72, 0.09), light);
	green = mix(green, vec3(0.87, 0.99, 0.26), light*light*light);

	// Fade the fine grooves as they turn edge-on, before they alias.
	float ridge = 90.0*skin.y + 1.3*sin(6.283185307*skin.x*3.0);
	float detail = 1.0 - smoothstep(0.25, 0.65, fwidth(ridge));
	if (!spine) {
		float groove = pow(0.5 + 0.5*cos(6.283185307*ridge), 3.0);
		green *= 1.0 + detail * (0.07 - 0.34*groove);
		// Darken the skin immediately around each thorn's foot.
		float along = skin.x * pattern.x;
		float nearest = round(along);
		float around = fract(skin.y - nearest*pattern.y/pattern.x + 0.5) - 0.5;
		vec2 offset = vec2((along-nearest)*3.0, around*23.0);
		green *= 1.0 - 0.44 * exp(-dot(offset, offset));
	}
	green += 0.05 * pow(max(0.0, dot(n, normalize(vec3(-0.35,-0.52,1)))), 16.0) * shade;
	color = vec4(green, 1);
}
