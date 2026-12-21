module

public import Positions

@[expose] public section

/-!
# Short transfers and the bottom of each column

Disk ranks start at zero. We keep the largest disk m on the start peg S.
For each disk x, bottom c x is the largest disk on its peg. For a bottom
disk d below m, the test counts earlier bottom disks and all smaller disks
whose eventual bottom has rank at least d. They must occupy distinct pegs
while d makes its first move. Two additional pegs are needed for that move.
-/

namespace Hanoi.Replay.Short
open Essential Propagation FirstSplit Metric

set_option autoImplicit false

variable {n p i : Nat} {S T : Fin p} {c : Board n p} {m d : Fin n}
  {f : Fin n → Fin n}

structure IsBottom (c : Board n p) (f : Fin n → Fin n) : Prop where
  same : ∀ x, c (f x) = c x
  greatest : ∀ x y, c y = c x → y ≤ f x

theorem nonempty (c : Board n p) (x : Fin n) :
    ranks (fun y => c y = c x) ≠ [] :=
  List.ne_nil_of_mem (a := x) (mem_ranks.mpr rfl)

noncomputable def bottom (c : Board n p) (x : Fin n) : Fin n :=
  (ranks (fun y => c y = c x)).max (nonempty c x)

theorem bottom_spec (c : Board n p) : IsBottom c (bottom c) where
  same x := (mem_ranks (A := fun y => c y = c x)).mp (List.max_mem (nonempty c x))
  greatest x y eq := List.le_max_of_mem ((mem_ranks (A := fun z => c z = c x) (i := y)).mpr eq)

theorem IsBottom.le (h : IsBottom c f) (x : Fin n) : x ≤ f x :=
  h.greatest x x rfl

theorem IsBottom.fixed (h : IsBottom c f) (x : Fin n) : f (f x) = f x := by
  have upper := h.greatest x _ ((h.same (f x)).trans (h.same x))
  have lower := h.le (f x)
  omega

theorem IsBottom.inj (h : IsBottom c f) {x y : Fin n}
    (hx : f x = x) (hy : f y = y) (eq : c x = c y) : x = y := by
  have a := h.greatest y x eq
  have b := h.greatest x y eq.symm
  omega

/-- The ranks that will use separate pegs just before d moves. -/
def Waiting (f : Fin n → Fin n) (d x : Fin n) : Prop :=
  x < d ∧ (f x = x ∨ d ≤ f x)

structure Ready (S T : Fin p) (m : Fin n) (c : Board n p) : Prop where
  source : c m = S
  clear : ∀ x, x < m → c x ≠ S ∧ c x ≠ T

structure Criterion (S T : Fin p) (m : Fin n) (c : Board n p) : Prop extends Ready S T m c where
  used : count (fun x => bottom c x = x) = min n (p-1)
  room : ∀ d, d < m → bottom c d = d → count (Waiting (bottom c) d) + 2 ≤ p

theorem Ready.below (h : Ready S T m c) (last : m.val+1=n)
    (floor : IsBottom c f) {x : Fin n} (lt : x < m) : f x < m := by
  have ne : f x ≠ m := by
    intro eq
    exact (h.clear x lt).1 ((floor.same x).symm.trans (by rw [eq,h.source]))
  omega

/-- The exact length on the first two nontrivial levels, with the
central pivot counted once. -/
theorem price (pos : 0 < n) (hi : n ≤ start i 3) :
    distance i n + 1 + 2 * min n (i+2) = 4*n := by
  have first (j : Nat) : start j 1 = 1 ∧ base j 1 = 1 := by
    induction j with
    | zero => simp [start,base]
    | succ j ih => rw [start,start,base,base,ih.1,ih.2]; decide
  have small (n : Nat) (lo : 0 < n) (hi : n ≤ i+2) : distance i n + 1 = 2*n := by
    have line := onLine (i := i) (n := n) (t := 1)
      (by rw [(first i).1]; exact lo) (by rw [Base.startTwo]; exact hi)
    rw [OnLine,(first i).1,(first i).2] at line
    omega
  by_cases low : n ≤ i+2
  · have := small n pos low
    omega
  have left := onLine (i := i) (n := i+2) (t := 2)
    (by rw [Base.startTwo]; omega) (by change i+2 ≤ start i 3; omega)
  have right := onLine (i := i) (n := n) (t := 2)
    (by rw [Base.startTwo]; omega) hi
  have := small (i+2) (by omega) (by omega)
  unfold OnLine at left right
  omega

end Hanoi.Replay.Short
