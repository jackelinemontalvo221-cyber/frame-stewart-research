module

public import FirstSplit
public import Metric

@[expose] public section

/-!
# Metric halves at a tight first split

A tight path already supplies a genuine shortest initial half on the
small disks. Once their tower is together, an optimal parent forces a
shortest upper half and a shortest return half on the small disks.
-/

namespace Hanoi.Replay.Halves
open Essential Propagation Metric FirstSplit

set_option autoImplicit false

variable {n k i : Nat} {P X Y : Fin (i+4)} {m d : Fin n}
  {xs pre tail : List (Move n (i+4))}

/-- The tightness inequality follows from an exact half length. -/
theorem tight {A D : Fin (i+3)} {a : Fin n} {zs : List (Move n (i+3))}
    (h : MetricHalf i A D a zs) (large : i+2 ≤ n) : Half i A D a zs :=
  ofShortest h.last h.idle h.legal large h.value

private theorem firstMoves (cut : Cut i P X Y m d xs pre tail) :
    Coverage.outer (d.val+1) pre = pre := by
  apply List.filter_eq_self.mpr
  intro a ha
  exact decide_eq_true (by have := cut.early a ha; omega)

/-- The first pivot is the first move of the largest disk of the reduced
problem. All earlier moves survive the low projection. -/
theorem firstHalf (legal : LegalPath (fun _ => P) xs) (cut : Cut i P X Y m d xs pre tail) :
    MetricHalf (i+1) P Y (Fin.last d.val) (trim (d.val+1) pre) ∧
    (∀ j, run (fun _ => P) (trim (d.val+1) pre) j =
      run (fun _ => P) pre (Fin.castLE d.isLt j)) ∧
    word (fun _ => P) (trim (d.val+1) pre) = word (fun _ => P) pre ∧
    word (fun _ => P) (trim (d.val+1) pre ++ [(Fin.last d.val,Y)]) =
      word (fun _ => P) (pre ++ [(d,Y)]) := by
  have leg := legal
  rw [cut.eq] at leg
  have initial := ((legalPath_append ..).mp leg).1
  have start : LegalPath (fun _ => P) (pre ++ [(d,Y)]) :=
    (legalPath_append ..).mpr ⟨initial, ((legalPath_append ..).mp leg).2.1, trivial⟩
  obtain ⟨_, board, letters, _⟩ := Metric.project d.isLt (b := fun _ => P)
    (fun _ => rfl) initial
  obtain ⟨projected, _, full, _⟩ := Metric.project d.isLt (b := fun _ => P)
    (fun _ => rfl) start
  have eq : trim (d.val+1) (pre ++ [(d,Y)]) =
      trim (d.val+1) pre ++ [(Fin.last d.val,Y)] := by
    rw [trim_append, trim_keep (a := (d,Y)) (Nat.lt_succ_self _)]
    rfl
  rw [eq] at projected full
  have kept := firstMoves cut
  have keepAll : Coverage.outer (d.val+1) (pre ++ [(d,Y)]) = pre ++ [(d,Y)] := by
    simpa [Coverage.outer] using kept
  rw [kept] at letters
  rw [keepAll] at full
  refine ⟨⟨rfl, ?_, projected, ?_⟩, board, letters, full⟩
  · rw [trim_visits d.isLt]
    rintro ⟨a, ha, eq⟩
    have bad : a.1 = d := eq
    exact (Fin.ne_of_lt (cut.early a ha)) bad
  · rw [trim_length, kept]
    exact cut.price

/-- The price of the upper and lower projections can be separated as
soon as the small tower is complete. -/
theorem prices {R T : Fin (i+3)} {j : Fin k} {ys : List (Move k (i+3))}
    (h : MetricHalf (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (home : ∀ l : Fin n, l.val < d.val+1 → run (fun _ => P) xs l = Y)
    (upper : Half i R T j ys) (count : n-(d.val+1) = k)
    (len : ys.length = (high (d.val+1) (fun _ => P) xs).length) :
    MetricHalf i R T j ys ∧
    (trim (d.val+1) xs).length = distance (i+1) (d.val+1) ∧
    (trim (d.val+1) tail).length = pre.length := by
  obtain ⟨legal, board, _, _⟩ := Metric.project (u := d.val+1) d.isLt (b := fun _ => P)
    (fun _ => rfl) ((legalPath_append ..).mp h.legal).1
  have allHome : run (fun _ => P) (trim (d.val+1) xs) = fun _ => Y := by
    funext l
    exact (board l).trans (home _ l.isLt)
  have low := tower_lower (i+1) (d.val+1) P Y (Ne.symm cut.source) _ legal allHome
  have highBound := pivotLower (i := i) upper.last upper.legal
    ⟨(j,T), by simp, rfl⟩ R (.inl rfl)
  simp only [List.length_append, List.length_cons, List.length_nil] at highBound
  have split := cut.split
  rw [count] at split
  have sum := length_split (d.val+1) (fun _ => P) xs
  have full := h.cost
  have price := cut.price
  refine ⟨⟨upper.last, upper.idle, upper.legal, by omega⟩, by omega, ?_⟩
  have pieces : (trim (d.val+1) xs).length =
      pre.length + ((trim (d.val+1) tail).length + 1) := by
    rw [cut.eq, trim_append, trim_keep (a := (d,Y)) (Nat.lt_succ_self _), List.length_append,
      List.length_cons, trim_length _ pre, firstMoves cut]
  omega

/-- The small transfer read back from Y toward P, with its actual word.
The full word includes the shared pivot and uses the original time order
reversed. The smaller disk indices are unchanged. -/
structure Reflected (P Y : Fin (i+4)) (d : Fin n) (pre tail : List (Move n (i+4)))
    (back : List (Move (d.val+1) (i+4))) : Prop where
  half : MetricHalf (i+1) Y P (Fin.last d.val) back
  board : run (fun _ => Y) back =
    place (run (fun _ => P) (trim (d.val+1) pre)) (Fin.last d.val) Y
  letters : word (fun _ => Y) back =
    (word (place (run (fun _ => P) pre) d Y) (Coverage.outer (d.val+1) tail)).reverse
  fullWord : word (fun _ => Y) (back ++ [(Fin.last d.val,P)]) =
    (word (run (fun _ => P) pre) (Coverage.outer (d.val+1) ((d,Y) :: tail))).reverse

theorem backHalf (legal : LegalPath (fun _ => P) xs) (cut : Cut i P X Y m d xs pre tail)
    (home : ∀ l : Fin n, l.val < d.val+1 → run (fun _ => P) xs l = Y)
    (len : (trim (d.val+1) tail).length = pre.length) :
    ∃ back, Reflected P Y d pre tail back := by
  obtain ⟨initial, agree, _, _⟩ := firstHalf legal cut
  have leg := legal
  rw [cut.eq] at leg
  have suffix := ((legalPath_append ..).mp leg).2
  obtain ⟨ok, stop, full, _⟩ := Metric.project d.isLt agree suffix
  have eq : trim (d.val+1) ((d,Y) :: tail) =
      (Fin.last d.val,Y) :: trim (d.val+1) tail :=
        trim_keep (a := (d,Y)) (Nat.lt_succ_self d.val)
  rw [eq] at ok stop full
  have final : run (run (fun _ => P) (trim (d.val+1) pre))
      ((Fin.last d.val,Y) :: trim (d.val+1) tail) = (fun _ => Y) := by
    funext l
    rw [stop, ← run_append, ← cut.eq]
    exact home _ l.isLt
  have idle : ¬ Visits (trim (d.val+1) tail) (Fin.last d.val) :=
    fun seen => cut.idle ((trim_visits d.isLt tail _).mp seen)
  have price : distance (i+1) (d.val+1) = 2 * (trim (d.val+1) tail).length + 1 := by
    rw [len, cut.price]
  obtain ⟨back, reverse, board, letters, big⟩ :=
    returnHalf (i := i+1) rfl initial.source ok final idle price
  refine ⟨back, reverse, board, ?_, by rw [big, full]⟩
  have keep : Coverage.outer (d.val+1) ((d,Y) :: tail) = (d,Y) :: Coverage.outer (d.val+1) tail :=
    by simp [Coverage.outer]
  rw [keep, word, word] at full
  rw [letters, (List.cons.inj full).2]

/-- In the home case both smaller problems are exact metric halves.
The inner problem is the physical ordered projection from FirstSplit. -/
theorem afterHome {r : Nat} {m d : Fin (r+k)} {j : Fin k}
    {xs pre tail : List (Move (r+k) (i+4))} {ys : List (Move k (i+3))}
    (h : MetricHalf (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : r = d.val+1) (inner : Inner i r P X Y m j xs ys)
    (home : ∀ l : Fin (r+k), l.val < r → run (fun _ => P) xs l = Y) :
    MetricHalf i (omitPeg Y P) (omitPeg Y X) j ys ∧
    (trim r xs).length = distance (i+1) r ∧
    ∃ back, Reflected P Y d pre tail back := by
  have same : ∀ l : Fin (r+k), l.val < d.val+1 → run (fun _ => P) xs l = Y :=
    fun l small => home l (by omega)
  have len : ys.length = (high (d.val+1) (fun _ => P) xs).length := by
    rw [← size]
    exact inner.length
  obtain ⟨metric, total, price⟩ := prices h cut same inner.half (by omega) len
  rw [← size] at total
  exact ⟨metric, total, backHalf ((legalPath_append ..).mp h.legal).1 cut same price⟩

end Hanoi.Replay.Halves
