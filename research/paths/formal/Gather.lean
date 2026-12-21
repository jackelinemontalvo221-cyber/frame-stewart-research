module

public import Arranged
public import Third
public import Bridge

@[expose] public section

/-!
# Returning from the clipped path to the original first group

On the third interval settlement is asserted at the endpoint. From
the fourth interval on there is also no outer move in the suffix.
-/

namespace Hanoi.Replay.GatherStage
open Essential Coverage Parity Propagation Bridge

set_option autoImplicit false

variable {r k i t : Nat} {P Y : Fin (i+4)} {c b : Board (r+k) (i+4)}
  {ms post : List (Move (r+k) (i+4))}

/-- One common conclusion for the third and all subsequent intervals. -/
theorem settled
    (level : 3 ≤ t)
    (lo : start (i+1) t ≤ r+k) (hi : r+k ≤ start (i+1) (t+1))
    (large : i+2 ≤ k)
    (s : Parity.Stage r Y c [] (outer r ms) post)
    (legal : LegalPath b ms)
    (agree : ∀ j : Fin (r+k), j.val < r → c j = b j)
    (pattern : Pattern (read (high r b ms)) (Others Y) P (2^(t-3)-1)
      0 (high r b ms).length)
    (layout : 4 ≤ t → ∃ cs, Budget.Arrangement cs r (t-3) Y c) :
    ∀ j : Fin (r+k), j.val < r →
      run c (outer r ms ++ post) j = Y ∧ (4 ≤ t → ¬ Visits post j) := by
  by_cases later : 4 ≤ t
  · obtain ⟨cs, arrangement⟩ := layout later
    have result := Arranged.ofObserved (t := t-3) s legal agree pattern
      (by omega) (by omega) (by omega) arrangement
    intro j old
    obtain ⟨_, idle, home⟩ := result j old
    exact ⟨home, fun _ => idle⟩
  · have eq : t = 3 := by omega
    subst t
    obtain ⟨a, _, star, chain⟩ := pattern
    have extended : Star (read (high r b ms)) (Others Y) P 0 (high r b ms).length := by
      intro X px ne
      obtain ⟨m, low, high, hit⟩ := star X px ne
      exact ⟨m, low, Nat.le_trans high chain.le, hit⟩
    intro j old
    exact ⟨Third.ofObserved (j := i+1) s legal agree extended lo hi j old, by omega⟩

/-- The splice keeps exactly the outer moves. Transfer the endpoint
and, when applicable, the absence of later outer moves. -/
theorem original {n p : Nat} {Y : Fin p} {c b : Board n p}
    {ms ys post : List (Move n p)} {V : Word p}
    (sp : Spliced r b c ms ys post V)
    (home : ∀ j : Fin n, j.val < r →
      run c (outer r ms ++ post) j = Y ∧ (4 ≤ t → ¬ Visits post j)) :
    ∀ j : Fin n, j.val < r →
      run b (ms ++ ys) j = Y ∧ (4 ≤ t → ¬ Visits ys j) := by
  intro j old
  exact ⟨sp.fix_end (Y := Y) (fun l hl => (home l hl).1) j old,
    fun later => sp.idle (fun l hl => (home l hl).2 later) j old⟩

/-- The last high observation can be included in the observed prefix
without changing its outer moves. -/
theorem originalAt {n p : Nat} {Y : Fin p} {c b : Board n p}
    {A B post : List (Move n p)} {a : Move n p} {V : Word p}
    (sp : Spliced r b c A (a :: B) post V)
    (same : outer r (A ++ [a]) = outer r A)
    (home : ∀ j : Fin n, j.val < r →
      run c (outer r (A ++ [a]) ++ post) j = Y ∧ (4 ≤ t → ¬ Visits post j)) :
    ∀ j : Fin n, j.val < r →
      run b (A ++ a :: B) j = Y ∧ (4 ≤ t → ¬ Visits (a :: B) j) := by
  rw [same] at home
  exact original sp home

end Hanoi.Replay.GatherStage
