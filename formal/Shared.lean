/-!
# Shared Busy Beaver Research Utilities

Cross-problem reusable Lean 4 definitions and lemmas live under `formal/Shared/`
and are re-exported from this root module.

Guidelines:
- Keep problem-specific theorems in their own library (`formal/<ProblemLib>/`).
- Promote a lemma here only when it is genuinely useful across multiple machines
  and free of problem-specific imports.
- Every exported theorem added here should have a `#print axioms` check below.
-/

namespace BusyBeaverResearch.Shared

/-- Sentinel theorem confirming the `Shared` library builds cleanly. -/
theorem shared_ready : True := trivial

end BusyBeaverResearch.Shared

#print axioms BusyBeaverResearch.Shared.shared_ready
