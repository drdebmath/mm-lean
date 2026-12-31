module

@[expose] public section

/-!
# Shared helper slot for `ff5_uni_reloc` / `fsfi_uni_reloc`

No declarations. `AsyncFiveSymFinishImage` imports `AsyncFiveFinishCorr`, so the single proof
lives in `AsyncFiveFinishCorr` (`ff5_uni_reloc`), and `fsfi_uni_reloc` applies it.
-/
