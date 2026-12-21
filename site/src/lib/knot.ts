import vertex from "./knot.vert?raw";
import fragment from "./knot.frag?raw";

// The vertex shader sweeps a grid along the knot and instances a smaller
// grid for the thorns. Only the phase changes between frames.
export function renderer(canvas: HTMLCanvasElement) {
	const gl = canvas.getContext("webgl2", { antialias: true });
	if (!gl || gl.isContextLost()) return;

	const program = gl.createProgram()!;
	for (const [type, source] of [[gl.VERTEX_SHADER, vertex], [gl.FRAGMENT_SHADER, fragment]] as const) {
		const shader = gl.createShader(type)!;
		gl.shaderSource(shader, source);
		gl.compileShader(shader);
		gl.attachShader(program, shader);
		gl.deleteShader(shader);
	}
	gl.linkProgram(program);
	if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
		console.error(gl.getProgramInfoLog(program));
		gl.deleteProgram(program);
		return;
	}
	gl.useProgram(program);
	gl.enable(gl.DEPTH_TEST);
	const phase = gl.getUniformLocation(program, "phase");
	const grid = gl.getUniformLocation(program, "grid");
	const spine = gl.getUniformLocation(program, "spine");
	// Fibonacci spacing distributes the thorns around the strand and
	// makes the last interval across the seam identical to the others.
	const thorns = 55;
	gl.uniform2f(gl.getUniformLocation(program, "pattern"), thorns, 21);

	const mesh = (rows: number, columns: number, copies: number) => {
		const indices = new Uint16Array(rows * columns * 6);
		for (let row = 0; row < rows; row++) {
			for (let column = 0; column < columns; column++) {
				const a = row * (columns + 1) + column;
				const b = a + columns + 1;
				indices.set([a, b, a + 1, a + 1, b, b + 1], 6 * (row * columns + column));
			}
		}
		const buffer = gl.createBuffer();
		gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, buffer);
		gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, indices, gl.STATIC_DRAW);
		return () => {
			gl.uniform2i(grid, rows, columns);
			gl.uniform1i(spine, Number(copies > 1));
			gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, buffer);
			gl.drawElementsInstanced(gl.TRIANGLES, indices.length, gl.UNSIGNED_SHORT, 0, copies);
		};
	};
	const period = 34_000;
	const strand = mesh(320, 52, 1);
	const spikes = mesh(8, 16, thorns);
	return (elapsed: number) => {
		// Two samples per CSS pixel keep the ribs distinct on low-DPI displays.
		const size = canvas.clientWidth * 2;
		if (canvas.width !== size || canvas.height !== size) {
			canvas.width = canvas.height = size;
			gl.viewport(0, 0, size, size);
		}
		gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
		gl.uniform1f(phase, (elapsed % period) / period);
		strand();
		spikes();
	};
}
