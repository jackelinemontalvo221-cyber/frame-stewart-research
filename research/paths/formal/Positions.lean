module

public import Main
public import CountFive
public import Unique

@[expose] public section

/-!
# Counting actual midpoint boards

We take the board after exactly floor(length/2) moves of an arbitrary
optimal transfer. It includes the largest disk, still on the start peg.
The count is a count of distinct boards, with the peg labels retained.
-/

namespace Hanoi.Replay.Positions
open Essential Propagation Budget Arranged Endpoints Converse CountFive

set_option autoImplicit false

variable {n p i t k : Nat} {S T : Fin (i+3)}

/-- The board immediately before the central move of some shortest
transfer between the two specified perfect towers. -/
def Midpoint (S T : Fin p) (board : Board n p) : Prop :=
  ∃ moves : List (Move n p), LegalPath (fun _ => S) moves ∧
    run (fun _ => S) moves = (fun _ => T) ∧ moves.length = frameStewart p n ∧
    run (fun _ => S) (moves.take (moves.length/2)) = board

private def Represents (t : Nat) (S T : Fin p) (ps : List (Fin p × Nat))
    (board : Board n p) : Prop :=
  ∃ cs, Ordered cs n t board ∧ Exact cs S T board ∧ code cs = ps ∧
    ∀ m : Fin n, m.val+1 = n → board m = S

private theorem representsOfMidpoint {board : Board n (i+3)} (level : 1 ≤ t)
    (lo : start i (t+2) ≤ n) (hi : n ≤ start i (t+3)) (ne : S ≠ T)
    (mid : Midpoint S T board) :
    ∃ ps, Admissible i n t S T ps ∧ Represents t S T ps board := by
  obtain ⟨moves,legal,finish,length,rfl⟩ := mid
  obtain ⟨m,left,right,cs,last,split,_,_,even,source,ord,ex⟩ :=
    Main.midpoint (by omega : 3 ≤ t+2) lo hi ne legal finish length
  have center : moves.take (moves.length/2) = left := by
    rw [show moves.length/2 = left.length by
      rw [split, List.length_append, List.length_cons]
      omega, split, List.take_left]
  rw [center]
  rw [Nat.add_sub_cancel] at ord
  refine ⟨code cs, Admissible.ofExact ne (by omega) ord ex,cs,ord,ex,rfl,?_⟩
  intro d ld
  rw [show d=m by omega]
  exact source

private theorem midpointOfCode {ps : List (Fin (i+3) × Nat)}
    (level : 1 ≤ t) (pos : 0 < n) (valid : Admissible i n t S T ps) :
    ∃ board : Board n (i+3), Midpoint S T board ∧ Represents t S T ps board := by
  let m : Fin n := ⟨n-1, by omega⟩
  have last : m.val+1 = n := by simp only [m]; omega
  obtain ⟨left,right,cs,metric,ord,ex,eq,legal,finish,length⟩ := realized valid level last
  refine ⟨run (fun _ => S) left,?_,cs,ord,ex,eq,?_⟩
  · refine ⟨_,legal,finish,length,?_⟩
    rw [length, metric.value, show (2*left.length+1)/2 = left.length by omega, List.take_left]
  · intro d ld
    rw [show d=m by omega]
    exact metric.source

/-- The number of admissible peg-and-length codes is exactly the number
of distinct labelled midpoint boards. -/
theorem count (level : 1 ≤ t) (lo : start i (t+2) ≤ n)
    (hi : n ≤ start i (t+3)) (ne : S ≠ T)
    (number : Exactly k (Admissible i n t S T)) :
    Exactly k (fun board : Board n (i+3) => Midpoint S T board) := by
  have pos : 0 < n := by have := Global.enough (by omega) lo; omega
  have unique : ∀ {a b : Board n (i+3)} {ps qs : List (Fin (i+3) × Nat)},
      Represents t S T ps a → Represents t S T qs b → (ps = qs ↔ a = b) := by
    rintro a b _ _ ⟨cs,ha,ea,rfl,srcA⟩ ⟨ds,hb,eb,rfl,srcB⟩
    let m : Fin n := ⟨n-1, by omega⟩
    have last : m.val+1 = n := by simp only [m]; omega
    exact sameCodes ha ea hb eb last (srcA m last) (srcB m last)
  obtain ⟨f,inj,surj⟩ := number
  have valid (j : Fin k) := (surj (f j)).mpr ⟨j,rfl⟩
  have ex (j : Fin k) := midpointOfCode level pos (valid j)
  let board := fun j => (ex j).choose
  have rep (j : Fin k) : Represents t S T (f j) (board j) := (ex j).choose_spec.2
  refine ⟨board,?_,?_⟩
  · intro x y eq
    exact inj x y ((unique (rep x) (rep y)).mpr eq)
  · intro b
    constructor
    · intro h
      obtain ⟨ps,good,r⟩ := representsOfMidpoint level lo hi ne h
      obtain ⟨j,rfl⟩ := (surj ps).mp good
      exact ⟨j,(unique (rep j) r).mp rfl⟩
    · rintro ⟨j,rfl⟩
      exact (ex j).choose_spec.1


/-- At any level on five pegs, there are six label orders for each
choice of the three column lengths. -/
theorem countFive {P X : Fin 5} (level : 1 ≤ t)
    (lo : start 2 (t+2) ≤ n) (hi : n ≤ start 2 (t+3)) (ne : P ≠ X) :
    Exactly (6 * triples n t) (fun board : Board n 5 => Midpoint P X board) :=
  count level lo hi ne (CountFive.codes ne)

/-- Throughout the requested interval there are 96 boards until 112
disks. Beginning at 113 the counts are 90, 78, 66, 54, 42, 30, 18, 6. -/
theorem count98to120 {P X : Fin 5} (lo : 98 ≤ n) (hi : n ≤ 120) (ne : P ≠ X) :
    Exactly (if n ≤ 112 then 96 else 6 * (241-2*n))
      (fun board : Board n 5 => Midpoint P X board) := by
  have low : start 2 (5+2) ≤ n := by simp [start]; omega
  have high : n ≤ start 2 (5+3) := by simpa [start] using hi
  have eq : 6 * triples n 5 = if n ≤ 112 then 96 else 6 * (241-2*n) := by
    simp [triples, choices, CountFive.lower, CountFive.upper, start]
    split <;> omega
  rw [← eq]
  exact countFive (by decide) low high ne

theorem count98 {P X : Fin 5} (ne : P ≠ X) :
    Exactly 96 (fun board : Board 98 5 => Midpoint P X board) :=
  count98to120 (n := 98) (by decide) (by decide) ne

theorem count120 {P X : Fin 5} (ne : P ≠ X) :
    Exactly 6 (fun board : Board 120 5 => Midpoint P X board) :=
  count98to120 (n := 120) (by decide) (by decide) ne

end Hanoi.Replay.Positions
