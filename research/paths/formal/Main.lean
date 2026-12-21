module

public import Induction
public import Endpoints

@[expose] public section

/-!
# The midpoint of a shortest transfer

Disk ranks begin at zero. There are i+3 physical pegs. A column of index
j uses the size bounds for j+3 pegs. The midpoint board is the board
immediately before the single largest-disk move. Moving that disk does
not change any of the auxiliary peg contents.

The main theorem gives the necessary midpoint conditions on the actual
input move list. Its assumptions do not include a split or any recursive
description of that list.
-/

namespace Hanoi.Replay.Main
open Essential Propagation Metric Budget Arranged Endpoints

set_option autoImplicit false

variable {n i t : Nat} {S T : Fin (i+3)} {moves : List (Move n (i+3))}

/-- Apply the half-path conclusion just before the largest disk moves. -/
theorem midpointOfLevel (half : Father.Level i t)
    (level : 3 ≤ t) (lo : start i t ≤ n) (hi : n ≤ start i (t+1)) (ne : S ≠ T)
    (legal : LegalPath (fun _ => S) moves) (finish : run (fun _ => S) moves = (fun _ => T))
    (length : moves.length = frameStewart (i+3) n) :
    ∃ m left right cs, m.val+1 = n ∧ moves = left ++ (m,T) :: right ∧
      ¬ Visits left m ∧ ¬ Visits right m ∧ left.length = right.length ∧
      run (fun _ => S) left m = S ∧
      Ordered cs n (t-2) (run (fun _ => S) left) ∧
      Exact cs S T (run (fun _ => S) left) := by
  have enough := Global.enough (by omega) lo
  let m : Fin n := ⟨n-1, by omega⟩
  have last : m.val+1 = n := by simp only [m]; omega
  obtain ⟨left, right, _, split, idle, forward, _, _, _, _⟩ :=
    splitFull last ne legal finish length
  obtain ⟨cs, ordered⟩ := (half forward lo hi).2 level
  have equal : left.length = right.length := by
    rw [split, List.length_append, List.length_cons, forward.value] at length
    omega
  exact ⟨m, left, right, cs, last, split, forward.idle, idle, equal,
    forward.source, ordered, exactColumns forward lo hi level ordered⟩

/-- Every shortest transfer in a closed level interval with t ≥ 3 has a
single central move of the largest disk from S to T. Each auxiliary peg
holds exactly one nonempty consecutive interval. Ordered gives the size
bounds from start j (t-1) to start j t, with j counting pegs beyond
three, and Exact gives the peg assignment and the interval endpoints. -/
theorem midpoint
    (level : 3 ≤ t) (lo : start i t ≤ n) (hi : n ≤ start i (t+1)) (ne : S ≠ T)
    (legal : LegalPath (fun _ => S) moves) (finish : run (fun _ => S) moves = (fun _ => T))
    (length : moves.length = frameStewart (i+3) n) :
    ∃ m left right cs, m.val+1 = n ∧ moves = left ++ (m,T) :: right ∧
      ¬ Visits left m ∧ ¬ Visits right m ∧ left.length = right.length ∧
      run (fun _ => S) left m = S ∧
      Ordered cs n (t-2) (run (fun _ => S) left) ∧
      Exact cs S T (run (fun _ => S) left) :=
  midpointOfLevel (Global.levels (by omega) i) level lo hi ne legal finish length

/-- Any comparison with all legal complete transfers gives exactly the
same length criterion as the numerical recurrence. -/
theorem minimum_iff (ne : S ≠ T) (legal : LegalPath (fun _ => S) moves)
    (finish : run (fun _ => S) moves = (fun _ => T)) :
    (∀ ys : List (Move n (i+3)), LegalPath (fun _ => S) ys →
        run (fun _ => S) ys = (fun _ => T) → moves.length ≤ ys.length) ↔
      moves.length = frameStewart (i+3) n := by
  obtain ⟨⟨xs, valid, dest, cost⟩, lower⟩ := frame_stewart_exact (i+3) n (by omega) S T ne
  constructor
  · intro optimal
    exact Nat.le_antisymm (by rw [← cost]; exact optimal xs valid dest) (lower moves legal finish)
  · intro eq ys valid dest
    rw [eq]
    exact lower ys valid dest

/-- No numerical optimum or level need be supplied. This version assumes
only the threshold and minimality among legal paths between the towers. -/
theorem ofLeastLength
    (enough : start i 3 ≤ n) (ne : S ≠ T) (legal : LegalPath (fun _ => S) moves)
    (finish : run (fun _ => S) moves = (fun _ => T))
    (optimal : ∀ ys : List (Move n (i+3)), LegalPath (fun _ => S) ys →
      run (fun _ => S) ys = (fun _ => T) → moves.length ≤ ys.length) :
    ∃ t, 3 ≤ t ∧ start i t ≤ n ∧ n ≤ start i (t+1) ∧
      ∃ m left right cs, m.val+1 = n ∧ moves = left ++ (m,T) :: right ∧
        ¬ Visits left m ∧ ¬ Visits right m ∧ left.length = right.length ∧
        run (fun _ => S) left m = S ∧
        Ordered cs n (t-2) (run (fun _ => S) left) ∧
        Exact cs S T (run (fun _ => S) left) := by
  have base : start i 2 ≤ n := by rw [next_start i 2] at enough; omega
  obtain ⟨s, e, eq, room⟩ := General.cell_exists i n base
  have hi : n < start i (s+2+1) := by rw [next_start i (s+2)]; omega
  have level : 3 ≤ s+2 := by
    by_cases h : s = 0
    · subst s
      exact (Nat.not_lt_of_ge enough hi).elim
    · omega
  have lo : start i (s+2) ≤ n := by omega
  exact ⟨s+2, level, lo, Nat.le_of_lt hi, midpoint level lo (Nat.le_of_lt hi) ne legal finish
    ((minimum_iff ne legal finish).mp optimal)⟩

end Hanoi.Replay.Main
