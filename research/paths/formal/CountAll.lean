module

public import Positions

@[expose] public section

/-!
# Counting labelled midpoint boards for every peg count

There are i+3 pegs at level t+2. The column labels contribute (i+1)!
orders. The lengths contribute the coefficient of degree n-1 in the
product of i+1 interval polynomials. We express polynomial coefficients
by the elementary convolution recurrence, over the natural numbers.

The proof lists all label orders and all length tuples without repeats,
pairs these lists, and uses the correspondence with actual boards.
-/

namespace Hanoi.Replay.CountAll
open Essential Propagation Converse CountFive

set_option autoImplicit false

variable {α β : Type} {n i t k m : Nat}

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k

/-- Allowed exponents in factor k, truncated at the desired degree m. -/
def exponents (t k m : Nat) : List Nat :=
  List.range' (start k (t+1)) (min m (start k (t+2)) + 1 - start k (t+1))

/-- Degree m in the product over j = 0,...,k-1 of the polynomials
sum of z^u for start j (t+1) ≤ u ≤ start j (t+2). -/
def coefficient (t : Nat) : Nat → Nat → Nat
  | 0, m => if m = 0 then 1 else 0
  | k+1, m => ((exponents t k m).map fun u => coefficient t k (m-u)).sum

private theorem listCount {xs : List α} (unique : xs.Nodup) (len : xs.length = k)
    {R : α → Prop} (spec : ∀ x, R x ↔ x ∈ xs) : Exactly k R := by
  subst k
  refine ⟨xs.get, fun i j eq => Fin.ext (unique.eq_of_getElem_eq i.isLt j.isLt eq), ?_⟩
  intro x
  rw [spec]
  exact List.mem_iff_get

private theorem product_length {xs : List α} {f : α → List β}
    (h : ∀ a ∈ xs, (f a).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h x List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem x ha)),List.length_cons,Nat.succ_mul]
    omega

/-- The leading entry distinguishes branches. -/
private theorem branch_nodup {xs : List α} {f : α → List (List α)} (nd : xs.Nodup)
    (each : ∀ x ∈ xs, (f x).Nodup) :
    (xs.flatMap fun x => (f x).map (x :: ·)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x hx
    exact List.pairwise_map.mpr ((each x hx).imp fun eq h => eq (List.cons.inj h).2)
  · apply nd.imp
    intro a b ne y hy z hz
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact fun h => ne (List.cons.inj h).1

/-- Each label can be used only once. -/
def orders [BEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap fun x => (orders k (xs.erase x)).map (x :: ·)

section Orders

variable [BEq α] [LawfulBEq α] {xs ys : List α}

private theorem orders_length (len : xs.length = k) :
    (orders k xs).length = factorial k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [orders, factorial, ← len]
    apply product_length
    intro x hx
    rw [List.length_map]
    exact ih (by rw [List.length_erase_of_mem hx, len, Nat.add_sub_cancel])

private theorem orders_nodup (nd : xs.Nodup) : (orders k xs).Nodup := by
  induction k generalizing xs with
  | zero => simp [orders]
  | succ k ih =>
    rw [orders]
    exact branch_nodup nd (fun x _ => ih (nd.erase x))

private theorem orders_mem (nd : xs.Nodup) :
    ys ∈ orders k xs ↔ ys.length = k ∧ ys.Nodup ∧ ys ⊆ xs := by
  induction k generalizing xs ys with
  | zero =>
    cases ys <;> simp [orders]
  | succ k ih =>
    rw [orders, List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨len,unique,sub⟩ := (ih (nd.erase x)).mp hz
      have off : x ∉ zs := by
        intro mem
        have bad := sub mem
        rw [nd.erase_eq_filter] at bad
        simp at bad
      refine ⟨congrArg Nat.succ len, List.nodup_cons.mpr ⟨off,unique⟩,?_⟩
      intro a ha
      exact (List.mem_cons.mp ha).elim (fun eq => eq.symm ▸ hx)
        (fun rest => List.erase_subset (sub rest))
    · rintro ⟨len,unique,sub⟩
      cases ys with
      | nil => simp at len
      | cons x zs =>
        obtain ⟨off,ndz⟩ := List.nodup_cons.mp unique
        refine ⟨x,sub List.mem_cons_self,List.mem_map.mpr ⟨zs,?_,rfl⟩⟩
        refine (ih (nd.erase x)).mpr ⟨Nat.succ.inj len,ndz,?_⟩
        intro a ha
        have ne : a ≠ x := by rintro rfl; contradiction
        exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x ha))

end Orders


/-- With k+1 columns, the first size is the exponent from factor k. -/
def tuples (t : Nat) : Nat → Nat → List (List Nat)
  | 0, m => if m = 0 then [[]] else []
  | k+1, m => (exponents t k m).flatMap fun u => (tuples t k (m-u)).map (u :: ·)

private theorem tuples_length : (tuples t k m).length = coefficient t k m := by
  induction k generalizing m with
  | zero => simp [tuples,coefficient]; split <;> rfl
  | succ k ih =>
    rw [tuples, coefficient, List.length_flatMap]
    simp only [List.length_map, ih]

private theorem tuples_nodup : (tuples t k m).Nodup := by
  induction k generalizing m with
  | zero => rw [tuples]; split <;> simp
  | succ k ih =>
    rw [tuples]
    exact branch_nodup (List.nodup_range' ..) (fun _ _ => ih)

private theorem exponents_mem {u : Nat} :
    u ∈ exponents t k m ↔ start k (t+1) ≤ u ∧ u ≤ start k (t+2) ∧ u ≤ m := by
  rw [exponents, List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨_,_,_⟩; omega
  · intro h; exact ⟨u - start k (t+1),by omega,by omega⟩

private def Fits (t : Nat) (us : List Nat) : Prop :=
  ∀ l u r, us = l ++ u :: r →
    start r.length (t+1) ≤ u ∧ u ≤ start r.length (t+2)

private theorem fits_cons {u : Nat} {us : List Nat} :
    Fits t (u :: us) ↔ (start us.length (t+1) ≤ u ∧ u ≤ start us.length (t+2)) ∧
      Fits t us := by
  constructor
  · intro h
    refine ⟨h [] u us rfl,?_⟩
    intro l v r eq
    exact h (u::l) v r (by rw [List.cons_append,← eq])
  · rintro ⟨bounds,h⟩ l v r eq
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      rw [← eq.1, ← eq.2]
      exact bounds
    | cons a l => exact h l v r (List.cons.inj eq).2

private theorem tuples_mem {us : List Nat} : us ∈ tuples t k m ↔
    us.length = k ∧ us.sum = m ∧ Fits t us := by
  induction k generalizing m us with
  | zero =>
    rw [tuples]
    cases us <;> split <;> simp_all [Fits] <;> omega
  | succ k ih =>
    rw [tuples,List.mem_flatMap]
    constructor
    · rintro ⟨u,hu,h⟩
      obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨len,total,fits⟩ := ih.mp hv
      obtain ⟨lo,hi,bound⟩ := exponents_mem.mp hu
      refine ⟨congrArg Nat.succ len, by rw [List.sum_cons,total]; omega,
        fits_cons.mpr ⟨?_,fits⟩⟩
      rw [len]
      exact ⟨lo,hi⟩
    · rintro ⟨len,total,fits⟩
      cases us with
      | nil => simp at len
      | cons u vs =>
        rw [List.sum_cons] at total
        have length : vs.length = k := Nat.succ.inj len
        obtain ⟨bounds,rest⟩ := fits_cons.mp fits
        rw [length] at bounds
        exact ⟨u, exponents_mem.mpr ⟨bounds.1,bounds.2,by omega⟩,
          List.mem_map.mpr ⟨vs,ih.mpr ⟨length,by omega,rest⟩,rfl⟩⟩

variable {S T : Fin (i+3)}

/-- A fixed order on the labelled auxiliary pegs. -/
def auxiliary (S T : Fin (i+3)) := ((List.finRange (i+3)).erase S).erase T

private theorem aux_length (ne : S ≠ T) : (auxiliary S T).length = i+1 := by
  have hs : S ∈ List.finRange (i+3) := by simp
  have ht : T ∈ (List.finRange (i+3)).erase S := (List.mem_erase_of_ne ne.symm).mpr (by simp)
  rw [auxiliary, List.length_erase_of_mem ht, List.length_erase_of_mem hs]
  simp

private theorem aux_nodup : (auxiliary S T).Nodup :=
  ((List.nodup_finRange _).erase _).erase _

private theorem aux_mem {a : Fin (i+3)} : a ∈ auxiliary S T ↔ a ≠ S ∧ a ≠ T := by
  rw [auxiliary, ((List.nodup_finRange _).erase _).erase_eq_filter,
    (List.nodup_finRange _).erase_eq_filter]
  simp [and_comm]


/-- Recover a list of pairs from its two projections, in their original
order. -/
private theorem zip_pair (ps : List (α × β)) :
    (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih => simp [ih]

private theorem adm_iff {ps : List (Fin (i+3) × Nat)} (ne : S ≠ T) (pos : 0 < n) :
    Admissible i n t S T ps ↔
      ps.map Prod.fst ∈ orders (i+1) (auxiliary S T) ∧
      ps.map Prod.snd ∈ tuples t (i+1) (n-1) := by
  rw [orders_mem aux_nodup, tuples_mem, List.length_map, List.length_map]
  constructor
  · intro h
    refine ⟨⟨h.count,h.distinct,?_⟩,h.count,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact aux_mem.mpr (h.safe x hx)
    · have total := h.total; omega
    · intro l u r eq
      obtain ⟨left,tail,rfl,rfl,rest⟩ := List.map_eq_append_iff.mp eq
      obtain ⟨a,right,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rest
      rw [List.length_map]
      exact h.sizes left a right rfl
  · rintro ⟨⟨len,unique,sub⟩,_,sum,fit⟩
    refine ⟨ne,len,by omega,unique,?_,?_⟩
    · intro a ha
      exact aux_mem.mp (sub (List.mem_map_of_mem ha))
    · rintro l u r rfl
      have bounds := fit (l.map Prod.snd) u.2 (r.map Prod.snd)
        (by rw [List.map_append,List.map_cons])
      simpa only [List.length_map] using bounds

/-- Zip every order with every allowed length tuple. -/
def codes (n t : Nat) (S T : Fin (i+3)) : List (List (Fin (i+3) × Nat)) :=
  (orders (i+1) (auxiliary S T)).flatMap fun labels =>
    (tuples t (i+1) (n-1)).map (List.zip labels)

private theorem zip_eq {a b : List α} {x y : List β} (ax : a.length = x.length)
    (byLen : b.length = y.length) (eq : a.zip x = b.zip y) : a = b ∧ x = y := by
  have first := congrArg (List.map Prod.fst) eq
  have second := congrArg (List.map Prod.snd) eq
  rw [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at first
  rw [List.map_snd_zip (by omega), List.map_snd_zip (by omega)] at second
  exact ⟨first,second⟩

private theorem aligned {a : List (Fin (i+3))} {u : List Nat}
    (ha : a ∈ orders (i+1) (auxiliary S T)) (hu : u ∈ tuples t (i+1) m) :
    a.length = u.length :=
  ((orders_mem aux_nodup).mp ha).1.trans (tuples_mem.mp hu).1.symm

theorem codes_unique : (codes n t S T).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    apply List.pairwise_map.mpr
    apply (tuples_nodup (t := t) (k := i+1) (m := n-1)).imp_of_mem
    intro u v hu hv ne eq
    exact ne (zip_eq (aligned ha hu) (aligned ha hv) eq).2
  · apply (orders_nodup (k := i+1) (aux_nodup (S := S) (T := T))).imp_of_mem
    intro a b ha hb ne x hx y hy eq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact ne (zip_eq (aligned ha hu) (aligned hb hv) eq).1

theorem codes_mem {ps : List (Fin (i+3) × Nat)} (ne : S ≠ T) (pos : 0 < n) :
    ps ∈ codes n t S T ↔ Admissible i n t S T ps := by
  rw [adm_iff ne pos,codes,List.mem_flatMap]
  constructor
  · rintro ⟨labels,hl,h⟩
    obtain ⟨us,hu,rfl⟩ := List.mem_map.mp h
    have len := aligned hl hu
    rw [List.map_fst_zip (by omega),List.map_snd_zip (by omega)]
    exact ⟨hl,hu⟩
  · rintro ⟨hl,hu⟩
    exact ⟨_,hl,List.mem_map.mpr ⟨_,hu,zip_pair ps⟩⟩

theorem codes_length (ne : S ≠ T) :
    (codes n t S T).length = factorial (i+1) * coefficient t (i+1) (n-1) := by
  rw [codes, ← orders_length (aux_length ne)]
  apply product_length
  intro labels _
  rw [List.length_map,tuples_length]

theorem countCodes (ne : S ≠ T) (pos : 0 < n) :
    Exactly (factorial (i+1) * coefficient t (i+1) (n-1)) (Admissible i n t S T) :=
  listCount codes_unique (codes_length ne) (fun _ => (codes_mem ne pos).symm)

/-- The full labelled midpoint count for any number of pegs. -/
theorem countBoards (level : 1 ≤ t) (lo : start i (t+2) ≤ n) (hi : n ≤ start i (t+3))
    (ne : S ≠ T) :
    Exactly (factorial (i+1) * coefficient t (i+1) (n-1))
      (fun board : Board n (i+3) => Positions.Midpoint S T board) :=
  Positions.count level lo hi ne (countCodes ne (by
    have enough := Global.enough (by omega) lo
    omega))

end Hanoi.Replay.CountAll
