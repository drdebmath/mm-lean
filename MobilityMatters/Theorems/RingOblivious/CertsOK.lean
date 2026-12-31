module

public import MobilityMatters.Theorems.RingOblivious.Certs

@[expose] public section

namespace MobilityMatters.Theorems.RingOblivious

/-- Every certificate tree checks out. This is a finite computation, done by Lean's kernel. -/
theorem certs_ok : (certs.all fun pt => checkTree (fun _ => none) pt.1 pt.2) = true := by
  decide +kernel

/-- The certificates are listed in the order of `patterns`. -/
theorem certs_patterns : certs.map Prod.fst = patterns := by
  decide +kernel

end MobilityMatters.Theorems.RingOblivious
