module

public import Terms
public import Columns

@[expose] public section

/-!
# Joining the first transfer and the remaining half problem

At level t the two halves of the first transfer use level t - 1, and the
remaining disks use one fewer peg at level t. Shape keeps the pair pattern
also at level two. The ordered columns are asserted from level three.
-/

namespace Hanoi.Replay.Father
open Essential Propagation FirstSplit Metric Halves Coverage Arranged

set_option autoImplicit false

variable {n i t r k : Nat}

def Shape (i t : Nat) (P X : Fin (i+3)) (m : Fin n) (xs : List (Move n (i+3))) : Prop :=
  Pattern (Coverage.read (word (fun _ => P) (xs ++ [(m,X)]))) (fun _ => True) P
    (2^(t-2)-1) 0 (word (fun _ => P) (xs ++ [(m,X)])).length ∧
  (3 ≤ t → ∃ cs, Ordered cs n (t-2) (run (fun _ => P) xs))

def Level (i t : Nat) : Prop :=
  ∀ {n : Nat} {P X : Fin (i+3)} {m : Fin n} {xs : List (Move n (i+3))},
    MetricHalf i P X m xs → start i t ≤ n → n ≤ start i (t+1) → Shape i t P X m xs

variable {P X Y : Fin (i+4)} {m d : Fin (r+k)} {j : Fin k}
  {xs pre tail A B : List (Move (r+k) (i+4))} {a : Move (r+k) (i+4)}
  {ys : List (Move k (i+3))}

/-- The two smaller disk ranges follow from the parent's support line. -/
theorem cells (level : 3 ≤ t)
    (lo : start (i+1) t ≤ r+k) (hi : r+k ≤ start (i+1) (t+1))
    (cut : Cut i P X Y m d xs pre tail) (size : r = d.val+1) :
    start (i+1) (t-1) ≤ r ∧ r ≤ start (i+1) t ∧
    start i t ≤ k ∧ k ≤ start i (t+1) := by
  have parent := cut.cells (t := t-1) (by rw [show t-1+1 = t by omega]; exact lo)
    (by rw [show t-1+2 = t+1 by omega]; exact hi)
  rw [← size, Nat.add_sub_cancel_left, show t-1+1 = t by omega, show t-1+2 = t+1 by omega] at parent
  exact parent

/-- Once the first tower has gathered, the actual remaining projection
is a shortest half path. The last argument supplies its shape and its
final full interval expressed on the original peg set. -/
theorem grow
    (previous : Level (i+1) (t-1)) (level : 3 ≤ t)
    (lo : start (i+1) t ≤ r+k) (hi : r+k ≤ start (i+1) (t+1))
    (h : MetricHalf (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : r = d.val+1) (inner : Inner i r P X Y m j xs ys)
    (home : ∀ l : Fin (r+k), l.val < r → run (fun _ => P) xs l = Y)
    (split : (d,Y) :: (tail ++ [(m,X)]) = A ++ a :: B) (large : r ≤ a.1.val)
    (stopped : t = 3 ∨ ∀ l : Fin (r+k), l.val < r → ¬ Visits (a :: B) l)
    (inners : MetricHalf i (omitPeg Y P) (omitPeg Y X) j ys →
      Shape i t (omitPeg Y P) (omitPeg Y X) j ys ∧
      Full (Coverage.read (high r (fun _ => P) (xs ++ [(m,X)]))) (Others Y)
        (high r (run (fun _ => P) pre) A).length
        (high r (fun _ => P) (xs ++ [(m,X)])).length) :
    Shape (i+1) t P X m xs ∧
    Full (Coverage.read (word (fun _ => P) (xs ++ [(m,X)]))) (fun _ => True)
      pre.length (word (fun _ => P) (xs ++ [(m,X)])).length := by
  obtain ⟨low, highBound, _, _⟩ := cells level lo hi cut size
  obtain ⟨upper, _, back, reverse⟩ := afterHome h cut size inner home
  obtain ⟨inside, full⟩ := inners upper
  obtain ⟨first, _, _, _⟩ := firstHalf ((legalPath_append ..).mp h.legal).1 cut
  have startLow : start (i+1) (t-1) ≤ d.val+1 := by rw [← size]; exact low
  have startHigh : d.val+1 ≤ start (i+1) (t-1+1) := by
    rw [← size, show t-1+1 = t by omega]
    exact highBound
  have left := (previous first startLow startHigh).1
  have right := (previous reverse.half startLow startHigh).1
  rw [show t-1-2 = t-3 by omega] at left right
  have final := Terms.parent level h.legal cut reverse split (by omega)
    (by rw [← size]; exact stopped) (by rw [← size]; exact full) left right
  refine ⟨⟨final.1, ?_⟩, final.2⟩
  intro _
  obtain ⟨cs, columns⟩ := inside.2 level
  have more : 0 < k := by have := j.isLt; omega
  have ordered := Columns.prepend columns (by omega) more
    (u := r) (final := run (fun _ => P) xs) (Y := Y)
    (by rw [show t-2+1 = t-1 by omega]; exact low)
    (by rw [show t-2+2 = t by omega]; exact highBound)
    home (liftPeg Y) (fun l _ => inner.finish l)
  exact ⟨_, ordered⟩

/-- One step earlier in the argument, before settlement is known, the
lower-level midpoint gives the initial columns needed in the clipped path.
Only outer coordinates below the first pivot are compared. -/
theorem layout {c : Board (r+k) (i+4)}
    (previous : Level (i+1) (t-1)) (level : 4 ≤ t)
    (lo : start (i+1) t ≤ r+k) (hi : r+k ≤ start (i+1) (t+1))
    (h : Half (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : r = d.val+1)
    (agree : ∀ l : Fin (r+k), l.val < r → c l = run (fun _ => P) pre l) :
    ∃ cs, Budget.Arrangement cs r (t-3) Y c := by
  obtain ⟨low, highBound, _, _⟩ := cells (by omega) lo hi cut size
  obtain ⟨first, endAt, _, _⟩ := firstHalf ((legalPath_append ..).mp h.legal).1 cut
  have startLow : start (i+1) (t-1) ≤ d.val+1 := by rw [← size]; exact low
  have startHigh : d.val+1 ≤ start (i+1) (t-1+1) := by
    rw [← size, show t-1+1 = t by omega]
    exact highBound
  obtain ⟨cs, ordered⟩ := (previous first startLow startHigh).2 (by omega)
  have link : ∀ l : Fin (d.val+1), l.val + 1 < d.val+1 →
      run (fun _ => P) (trim (d.val+1) pre) l = c (Fin.castLE d.isLt l) := by
    intro l lt
    rw [endAt, agree _ (by simp; omega)]
  have answer := Columns.layout ordered d.isLt link Y
  have existsCols : ∃ qs, Budget.Arrangement qs (d.val+1) (t-1-2) Y c := ⟨_, answer⟩
  rw [show t-1-2 = t-3 by omega, ← size] at existsCols
  exact existsCols

/-- The first lower-level pattern is already available from tightness.
It is the literal initial segment of the original half word, with the
pivot edge included. -/
theorem early
    (previous : Level (i+1) (t-1)) (level : 3 ≤ t)
    (lo : start (i+1) t ≤ r+k) (hi : r+k ≤ start (i+1) (t+1))
    (h : Half (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : r = d.val+1) :
    Pattern (Coverage.read ((word (fun _ => P) (xs ++ [(m,X)])).take (pre.length+1)))
      (fun _ => True) P (2^(t-3)-1) 0 (pre.length+1) := by
  obtain ⟨low, highBound, _, _⟩ := cells level lo hi cut size
  obtain ⟨first, _, _, letters⟩ := firstHalf ((legalPath_append ..).mp h.legal).1 cut
  have startLow : start (i+1) (t-1) ≤ d.val+1 := by rw [← size]; exact low
  have startHigh : d.val+1 ≤ start (i+1) (t-1+1) := by
    rw [← size, show t-1+1 = t by omega]
    exact highBound
  have pattern := (previous first startLow startHigh).1
  have split : xs ++ [(m,X)] = (pre ++ [(d,Y)]) ++ (tail ++ [(m,X)]) := by
    simp [cut.eq]
  have sizeWord : (word (fun _ => P) (pre ++ [(d,Y)])).length = pre.length+1 := by simp
  have head : (word (fun _ => P) (xs ++ [(m,X)])).take (pre.length+1) =
      word (fun _ => P) (pre ++ [(d,Y)]) := by
    rw [split, word_append, ← sizeWord, List.take_left]
  rw [letters, sizeWord, show t-1-2=t-3 by omega] at pattern
  rw [head]
  exact pattern

end Hanoi.Replay.Father
