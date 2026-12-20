import HanoiAllExact

/- Inspect the standard-library result alone. No Challenge or Mathlib import. -/
#check Hanoi.frame_stewart_exact
#check Hanoi.frameStewart_recurrence
#check Hanoi.grosu_exact
#print axioms Hanoi.Replay.AllPegWitness.upgrade
#print axioms Hanoi.Replay.AllPegWitness.supply
#print axioms Hanoi.frameStewart_recurrence
#print axioms Hanoi.frame_stewart_exact
#print axioms Hanoi.grosu_exact

-- Test both existential and universal clauses, with five pegs and no disk bound.
theorem audit_five_core (n : Nat) (a b : Fin 5) (h : a ≠ b) :
    (∃ moves : List (Hanoi.Move n 5),
      Hanoi.LegalPath (fun _ => a) moves ∧
      Hanoi.run (fun _ => a) moves = (fun _ => b) ∧
      moves.length = Hanoi.frameStewart 5 n) ∧
    (∀ moves : List (Hanoi.Move n 5),
      Hanoi.LegalPath (fun _ => a) moves →
      Hanoi.run (fun _ => a) moves = (fun _ => b) →
      Hanoi.frameStewart 5 n ≤ moves.length) :=
  Hanoi.frame_stewart_exact 5 n (by decide) a b h

#print axioms audit_five_core
