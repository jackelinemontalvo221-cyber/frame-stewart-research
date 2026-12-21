module

public import CountAll

@[expose] public section

/-!
# Shape of the midpoint count within one level

Here t is the physical level minus two. For k interval factors the
smallest degree is limit (t+1) k, the largest is limit (t+2) k. Sliding
the most recent factor one place compares two coefficients of the
previous product and gives the exact first difference.
-/

namespace Hanoi.Replay.Profile
open Propagation CountAll CountFive Positions

set_option autoImplicit false

variable {k n t i a b m x y : Nat}

/-- Sum of the first k breakpoints with the same level parameter. -/
def limit (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => limit r k + start k r

theorem endpoint (t i : Nat) : limit (t+1) (i+1) + 1 = start i (t+2) := by
  induction i with
  | zero => simp [limit,start]
  | succ i ih =>
    conv => rhs; rw [start]
    rw [limit,show t+1+1=t+2 by omega]
    omega

private theorem start_pos (t i : Nat) : 0 < start i (t+1) := by
  rw [next_start]
  have := width_pos i t
  omega

private theorem start_inc (t i : Nat) : start i (t+1) < start i (t+2) := by
  rw [next_start i (t+1)]
  have := width_pos i (t+1)
  omega

theorem ordered (t k : Nat) : limit (t+1) k ≤ limit (t+2) k := by
  induction k with
  | zero => simp [limit]
  | succ k ih =>
    rw [limit,limit]
    have := start_inc t k
    omega

private theorem map_zero {f : Nat → Nat} {xs : List Nat} (zero : ∀ u ∈ xs, f u = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,zero x List.mem_cons_self,
      ih (fun u hu => zero u (List.mem_cons_of_mem x hu)),Nat.zero_add]

/-- Outside its support the coefficient is zero. -/
theorem outside (h : m < limit (t+1) k ∨ limit (t+2) k < m) :
    coefficient t k m = 0 := by
  induction k generalizing m with
  | zero =>
    rw [limit,limit] at h
    rw [coefficient,ite_eq_right (by omega)]
  | succ k ih =>
    rw [limit,limit] at h
    rw [coefficient]
    apply map_zero
    intro u hu
    rw [exponents,List.mem_range'] at hu
    obtain ⟨j,bound,eq⟩ := hu
    rw [Nat.one_mul] at eq
    apply ih
    omega

/-- The first coefficient equals one, since every size is forced. -/
theorem leftEnd (t k : Nat) : coefficient t k (limit (t+1) k) = 1 := by
  induction k with
  | zero => simp [limit,coefficient]
  | succ k ih =>
    rw [limit,coefficient,exponents]
    have inc := start_inc t k
    have len : min (limit (t+1) k + start k (t+1)) (start k (t+2)) + 1 - start k (t+1) =
        (min (limit (t+1) k + start k (t+1)) (start k (t+2)) - start k (t+1)) + 1 := by
      omega
    rw [len,List.range'_succ,List.map_cons,List.sum_cons,Nat.add_sub_cancel,ih]
    suffices tail : ((List.range' (start k (t+1)+1)
        (min (limit (t+1) k + start k (t+1)) (start k (t+2)) - start k (t+1))).map
        (fun u => coefficient t k (limit (t+1) k + start k (t+1) - u))).sum = 0 by
      rw [tail]
    apply map_zero
    intro u hu
    rw [List.mem_range'] at hu
    obtain ⟨j,bound,eq⟩ := hu
    rw [Nat.one_mul] at eq
    exact outside (.inl (by omega))

/-- Coefficient with a shift and zero extension to negative degrees. -/
private def sample (t k m a : Nat) :=
  if a ≤ m then coefficient t k (m-a) else 0

private theorem shift (t k m a r : Nat) :
    (List.range' (a+1) r).map (fun u => coefficient t k (m+1-u)) =
      (List.range' a r).map (fun u => coefficient t k (m-u)) := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,List.map_cons,ih (a+1)]
    simp

private theorem slide (t k m : Nat) :
    coefficient t (k+1) (m+1) + sample t k m (start k (t+2)) =
      coefficient t (k+1) m + sample t k (m+1) (start k (t+1)) := by
  rw [coefficient,coefficient,exponents,exponents]
  unfold sample
  have inc := start_inc t k
  by_cases small : m+1 < start k (t+1)
  · rw [show min (m+1) (start k (t+2)) + 1 - start k (t+1) = 0 by omega,
      show min m (start k (t+2)) + 1 - start k (t+1) = 0 by omega,
      ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  rw [ite_eq_left (show start k (t+1) ≤ m+1 by omega)]
  by_cases big : start k (t+2) ≤ m
  · rw [ite_eq_left big, Nat.min_eq_right (by omega : start k (t+2) ≤ m+1), Nat.min_eq_right big,
      show start k (t+2) + 1 - start k (t+1) = start k (t+2) - start k (t+1) + 1 by omega]
    conv => lhs; rw [List.range'_succ,List.map_cons,shift,List.sum_cons]
    rw [List.range'_concat (s := start k (t+1)) (n := start k (t+2) - start k (t+1)),
      Nat.one_mul, Nat.add_sub_of_le (Nat.le_of_lt inc),List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · rw [ite_eq_right big,Nat.min_eq_left (by omega : m+1 ≤ start k (t+2)),
      Nat.min_eq_left (by omega : m ≤ start k (t+2)),
      show m+1+1 - start k (t+1) = m+1 - start k (t+1) + 1 by omega,
      List.range'_succ,List.map_cons,shift,List.sum_cons]
    omega


private theorem sample_eq (ih : ∀ x y, x+y = limit (t+1) k + limit (t+2) k →
    coefficient t k x = coefficient t k y)
    (sum : x+y = a+b+limit (t+1) k+limit (t+2) k) :
    sample t k x a = sample t k y b := by
  unfold sample
  split <;> split
  · exact ih _ _ (by omega)
  · exact outside (.inr (by omega))
  · exact (outside (.inr (by omega))).symm
  · rfl

/-- Reflection across the middle of the support, including any leading
or trailing zero coefficients within the reflected range. -/
theorem symmetry (t k x y : Nat) (sum : x+y = limit (t+1) k + limit (t+2) k) :
    coefficient t k x = coefficient t k y := by
  induction k generalizing x y with
  | zero =>
    rw [limit,limit] at sum
    exact congrArg _ (show x=y by omega)
  | succ k ih =>
    induction x generalizing y with
    | zero =>
      have pos : 0 < limit (t+1) (k+1) := by
        rw [limit]; have := start_pos t k; omega
      rw [outside (.inl pos),outside (.inr (by omega))]
    | succ x prev =>
      have before := prev (y+1) (by omega)
      have left := slide t k x
      have right := slide t k y
      rw [limit,limit] at sum
      have front := sample_eq (x := x) (y := y+1)
        (a := start k (t+2)) (b := start k (t+1)) ih (by omega)
      have back := sample_eq (x := x+1) (y := y)
        (a := start k (t+1)) (b := start k (t+2)) ih (by omega)
      omega

theorem rightEnd (t k : Nat) : coefficient t k (limit (t+2) k) = 1 :=
  (symmetry t k _ (limit (t+1) k) (by omega)).trans (leftEnd t k)

private theorem rise (ih : ∀ x y, x ≤ y → x+y ≤ limit (t+1) k + limit (t+2) k →
    coefficient t k x ≤ coefficient t k y)
    (side : 2*m+1 ≤ limit (t+1) (k+1) + limit (t+2) (k+1)) :
    coefficient t (k+1) m ≤ coefficient t (k+1) (m+1) := by
  have line := slide t k m
  suffices grow : sample t k m (start k (t+2)) ≤ sample t k (m+1) (start k (t+1)) by
    omega
  rw [limit,limit] at side
  have inc := start_inc t k
  unfold sample
  split
  · rw [ite_eq_left (by omega)]
    exact ih _ _ (by omega) (by omega)
  · exact Nat.zero_le _

/-- Moving closer to the center cannot decrease the count. The
hypotheses allow the second point to cross the center. -/
theorem inward (t k x y : Nat) (le : x ≤ y)
    (side : x+y ≤ limit (t+1) k + limit (t+2) k) :
    coefficient t k x ≤ coefficient t k y := by
  induction k generalizing x y with
  | zero =>
    rw [limit,limit] at side
    rw [show x=y by omega]
    exact Nat.le_refl _
  | succ k ih =>
    have half (z) (lo : x ≤ z)
        (hi : 2*z ≤ limit (t+1) (k+1) + limit (t+2) (k+1)) :
        coefficient t (k+1) x ≤ coefficient t (k+1) z := by
      induction z with
      | zero => rw [show x=0 by omega]; exact Nat.le_refl _
      | succ z prev =>
        by_cases same : x = z+1
        · rw [same]; exact Nat.le_refl _
        · exact Nat.le_trans (prev (by omega) (by omega)) (rise ih (by omega))
    by_cases low : 2*y ≤ limit (t+1) (k+1) + limit (t+2) (k+1)
    · exact half y le low
    · let z := limit (t+1) (k+1) + limit (t+2) (k+1) - y
      rw [symmetry t (k+1) y z (by unfold z; omega)]
      exact half z (by unfold z; omega) (by unfold z; omega)

theorem positive (lo : limit (t+1) k ≤ m) (hi : m ≤ limit (t+2) k) :
    0 < coefficient t k m := by
  have one := inward t k _ m lo (by omega)
  rw [leftEnd] at one
  exact one


private theorem widths (t k : Nat) :
    start k (t+2) + start (k+1) (t+1) ≤
    start (k+1) (t+2) + start k (t+1) := by
  rw [next_start k (t+1),next_start (k+1) (t+1)]
  conv => rhs; rw [width]
  omega

private theorem strictRise (lo : limit (t+1) (k+1) ≤ m)
    (side : 2*m+1 < limit (t+1) (k+1)+limit (t+2) (k+1))
    (active : m < limit (t+2) k + start k (t+1)) :
    coefficient t (k+1) m < coefficient t (k+1) (m+1) := by
  induction k generalizing m with
  | zero =>
    rw [limit,limit] at lo
    rw [limit] at active
    omega
  | succ k ih =>
    have line := slide t (k+1) m
    suffices grow : sample t (k+1) m (start (k+1) (t+2)) <
        sample t (k+1) (m+1) (start (k+1) (t+1)) by omega
    rw [limit] at lo
    change 2*m+1 < (limit (t+1) (k+1) + start (k+1) (t+1)) +
      (limit (t+2) (k+1) + start (k+1) (t+2)) at side
    have inc := start_inc t (k+1)
    unfold sample
    rw [ite_eq_left (show start (k+1) (t+1) ≤ m+1 by omega)]
    have pos : 0 < coefficient t (k+1) (m+1 - start (k+1) (t+1)) :=
      positive (by omega) (by omega)
    split
    next paid =>
      by_cases early : m - start (k+1) (t+2) < limit (t+1) (k+1)
      · rw [outside (.inl early)]
        exact pos
      have room : m - start (k+1) (t+2) < limit (t+2) k + start k (t+1) := by
        rw [limit] at active
        have := widths t k
        omega
      have grow := ih (by omega) (by omega) room
      exact Nat.lt_of_lt_of_le grow (inward t (k+1) _ _ (by omega) (by omega))
    next => exact pos

/-- The only flat part on the left half comes from a tie at the center
or saturation of all factors except the widest one. -/
theorem rise_iff (lo : limit (t+1) (k+1) ≤ m)
    (side : 2*m+1 ≤ limit (t+1) (k+1)+limit (t+2) (k+1)) :
    coefficient t (k+1) m < coefficient t (k+1) (m+1) ↔
      2*m+1 < limit (t+1) (k+1)+limit (t+2) (k+1) ∧
      m < limit (t+2) k + start k (t+1) := by
  refine ⟨?_, fun ⟨s,a⟩ => strictRise lo s a⟩
  intro rise
  constructor
  · apply Nat.lt_of_le_of_ne side
    intro tie
    have eq := symmetry t (k+1) m (m+1) (by omega)
    omega
  · apply Nat.lt_of_not_ge
    intro full
    have line := slide t k m
    have past : sample t k (m+1) (start k (t+1)) = 0 := by
      rw [sample,ite_eq_left (by omega)]
      exact outside (.inr (by omega))
    omega


/-- Number of labelled boards at offset x in the closed level whose
first disk count is start i (t+2). -/
def boards (i t x : Nat) :=
  factorial (i+1) * coefficient t (i+1) (limit (t+1) (i+1) + x)

theorem count {S T : Fin (i+3)} (ne : S ≠ T) (level : 1 ≤ t)
    (room : x ≤ width i (t+2)) :
    Exactly (boards i t x)
      (fun c : Board (start i (t+2)+x) (i+3) => Midpoint S T c) := by
  have high : start i (t+2)+x ≤ start i (t+3) := by
    rw [next_start i (t+2)]
    omega
  have position : limit (t+1) (i+1) + x = start i (t+2)+x-1 := by
    have := endpoint t i; omega
  rw [boards,position]
  exact countBoards level (by omega) high ne

private theorem span (t i : Nat) :
    limit (t+2) (i+1) = limit (t+1) (i+1) + width i (t+2) := by
  have a := endpoint t i
  have b : limit (t+2) (i+1) + 1 = start i (t+3) := endpoint (t+1) i
  rw [next_start i (t+2)] at b
  omega

theorem reflected (sum : x+y = width i (t+2)) :
    boards i t x = boards i t y := by
  unfold boards
  exact congrArg _ (symmetry t _ _ _ (by rw [span]; omega))

theorem endpoints (t i : Nat) : boards i t 0 = factorial (i+1) ∧
    boards i t (width i (t+2)) = factorial (i+1) := by
  have low : boards i t 0 = factorial (i+1) := by simp [boards,leftEnd]
  exact ⟨low,(reflected (y := 0) (by omega)).trans low⟩

theorem weak (le : x ≤ y) (side : x+y ≤ width i (t+2)) : boards i t x ≤ boards i t y := by
  unfold boards
  exact Nat.mul_le_mul_left _ (inward t _ _ _ (by omega) (by rw [span]; omega))

/-- Number of strictly increasing steps from the left. Equivalently,
this is the smaller of half the total width rounded down and the
combined width of all factors other than the widest. -/
def firstPeak (i t : Nat) := min (width i (t+2) / 2) (width i (t+2) - width i (t+1))

private theorem fac_pos (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => decide
  | succ k ih => rw [factorial]; exact Nat.mul_pos (by omega) ih

theorem riseAt (side : 2*x+1 ≤ width i (t+2)) :
    boards i t x < boards i t (x+1) ↔ x < firstPeak i t := by
  let m := limit (t+1) (i+1) + x
  have add : limit (t+2) i + start i (t+1) + width i (t+1) =
      limit (t+1) (i+1) + width i (t+2) := by
    rw [← span,limit]
    rw [next_start i (t+1),Nat.add_assoc]
  have eq := rise_iff (t := t) (k := i) (m := m)
    (by unfold m; omega) (by rw [span]; unfold m; omega)
  change factorial (i+1) * coefficient t (i+1) m <
    factorial (i+1) * coefficient t (i+1) (m+1) ↔ _
  have sp := span t i
  unfold firstPeak
  constructor
  · intro lt
    have h := eq.mp (Nat.lt_of_mul_lt_mul_left lt)
    unfold m at h
    omega
  · intro less
    apply Nat.mul_lt_mul_of_pos_left _ (fac_pos _)
    apply eq.mpr
    unfold m
    omega


private theorem middle (i t : Nat) : 2 * firstPeak i t ≤ width i (t+2) := by
  unfold firstPeak
  omega

private theorem leftHalf (side : 2*x ≤ width i (t+2)) :
    boards i t x ≤ boards i t (firstPeak i t) ∧
    (boards i t x = boards i t (firstPeak i t) ↔ firstPeak i t ≤ x) := by
  have inside := middle i t
  by_cases before : x < firstPeak i t
  · have step := (riseAt (i := i) (t := t) (x := x) (by omega)).mpr before
    have reach := weak (i := i) (t := t) (x := x+1) (y := firstPeak i t)
      (by omega) (by omega)
    omega
  have constant : boards i t x = boards i t (firstPeak i t) := by
    induction x with
    | zero =>
      rw [show firstPeak i t = 0 by omega]
    | succ x ih =>
      by_cases same : x+1 = firstPeak i t
      · rw [same]
      have weakStep := weak (i := i) (t := t) (x := x) (y := x+1)
        (by omega) (by omega)
      have test := riseAt (i := i) (t := t) (x := x) (by omega)
      have prev := ih (by omega) (by omega)
      omega
  omega

/-- The maximum is attained precisely on the closed interval from
firstPeak to its reflection. -/
theorem maximum (room : x ≤ width i (t+2)) :
    boards i t x ≤ boards i t (firstPeak i t) ∧
    (boards i t x = boards i t (firstPeak i t) ↔
      firstPeak i t ≤ x ∧ x + firstPeak i t ≤ width i (t+2)) := by
  have inside := middle i t
  by_cases side : 2*x ≤ width i (t+2)
  · have := leftHalf side
    omega
  · let y := width i (t+2) - x
    have flip : x+y = width i (t+2) := by unfold y; omega
    rw [reflected flip]
    have := leftHalf (i := i) (t := t) (x := y) (by omega)
    omega

/-- At each breakpoint, only the order of auxiliary labels is free. -/
theorem breakpoint {S T : Fin (i+3)} (ne : S ≠ T) (level : 1 ≤ t) :
    Exactly (factorial (i+1))
      (fun c : Board (start i (t+2)) (i+3) => Midpoint S T c) := by
  have total := count ne level (Nat.zero_le (width i (t+2)))
  rw [(endpoints t i).1] at total
  exact total

end Hanoi.Replay.Profile
