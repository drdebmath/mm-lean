"""Model check n = 7, k = 7 for a sample of port labellings (oriented, alternating, 6 others)."""
import random, time
import modelcheck as mc
rng = random.Random(3)
labs = [0, 0b1010101, 0b0001111] + [rng.randrange(128) for _ in range(5)]
for lab in labs:
    t = time.time()
    ns, nf = mc.check(7, 7, lab)
    print(f"n=7 lab={lab:07b}: OK, {ns} reachable states, {time.time()-t:.1f}s", flush=True)
