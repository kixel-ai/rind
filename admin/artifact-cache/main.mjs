import { DurableObject } from 'cloudflare:workers';
import { Coordinator } from './worker.mjs';
export { default } from './worker.mjs';

export class Package extends DurableObject {
    cache = new Coordinator(this.ctx.storage.sql, this.env.ARTIFACTS);

    fetch(request) {
        return this.cache.fetch(request);
    }
}
