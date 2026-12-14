# Conjectures — BB(6) Holdout Junk-Stack Bouncer

- **`CONJ-001`** `[CONJECTURE]`: For every `Z ≥ 2` and every finite word `J`, the machine started at `0^∞ A>0 1 0 1^Z J 0^∞` reaches a configuration of the same form without halting. With `OBS-001` this implies the machine never halts. Target proof: a two-DFA CTL certificate checked by `BusyBeaver.CtlCert.ctl_certificate_implies_is_does_not_halt` (`upstream/cryptids/BusyBeaver/Calculi/CtlCertificate.lean`).
