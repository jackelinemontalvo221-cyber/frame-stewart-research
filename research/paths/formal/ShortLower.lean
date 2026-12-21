module

public import ShortCore

@[expose] public section

/-!
# Necessity of the short-interval condition

At the first move of d, each smaller disk whose bottom is at least d
has already moved and must move again. Equality in the total length
bound therefore makes every such disk a one-move disk on that prefix.
-/

namespace Hanoi.Replay.Short
open Essential Propagation Metric

set_option autoImplicit false

variable {n p i : Nat} {S T : Fin p} {c : Board n p} {m d x y : Fin n}
  {f : Fin n → Fin n} {xs ys : List (Move n p)}

private theorem fee {x : Fin n} (v : Visits xs x) : 0 < movesOf [x] xs := by
  obtain ⟨a,ha,eq⟩ := v
  exact List.countP_pos_iff.mpr ⟨a,ha,by simp [eq]⟩

private theorem stationary (idle : ¬ Visits xs d) (c : Board n p) : run c xs d = c d :=
  run_stationary _ _ _ (fun a ha eq => idle ⟨a,ha,eq⟩)

/-- A larger disk cannot arrive on the peg of an unmoved smaller disk. -/
private theorem stayApart (lt : x < y) (leg : LegalPath c xs)
    (idle : ¬ Visits xs x) (off : c x ≠ c y) : run c xs x ≠ run c xs y := by
  induction xs generalizing c with
  | nil => exact off
  | cons a xs ih =>
    obtain ⟨z,A⟩ := a
    have ne : x ≠ z := fun e => idle ⟨_,List.mem_cons_self,e.symm⟩
    refine ih leg.2 (fun ⟨b,hb,e⟩ => idle ⟨b,List.mem_cons_of_mem _ hb,e⟩) ?_
    by_cases eq : y = z
    · subst z
      simpa [place,ne] using (leg.1.2 x lt).2
    · simpa [place,ne,eq] using off

/-- A disk no smaller than an unvisited rank d is still on S. -/
private theorem larger (bound : d ≤ y) (leg : LegalPath (fun _ => S) xs)
    (idle : ¬ Visits xs d) : run (fun _ => S) xs y = S := by
  by_cases eq : d = y
  · subst y; exact stationary idle _
  apply stationary
  intro hit
  obtain ⟨pre,A,tail,rfl,clean⟩ := first_disk_move y xs hit
  have step := ((legalPath_append ..).mp leg).2.1
  have dy : d < y := by omega
  have earlier : ¬ Visits pre d :=
    fun ⟨a,ha,e⟩ => idle ⟨a,List.mem_append_left _ ha,e⟩
  exact (step.2 d dy).1 ((stationary earlier _).trans
    (run_stationary (fun _ => S) y pre clean).symm)

private theorem firstCut
    (dest : run (fun _ => S) xs d ≠ S) :
    ∃ pre tail Z, xs = pre ++ (d,Z) :: tail ∧ ¬ Visits pre d := by
  have hit : Visits xs d := by
    apply Classical.byContradiction
    exact fun h => dest (stationary h _)
  obtain ⟨pre,Z,tail,rfl,clean⟩ := first_disk_move d xs hit
  exact ⟨pre,tail,Z,rfl,fun ⟨a,ha,e⟩ => clean a ha e⟩

private theorem splitFee {pre rest : List (Move n p)} {A : Fin p}
    (leg : LegalPath (fun _ => S) (pre ++ (d,A)::rest))
    (floor : IsBottom (run (fun _ => S) (pre ++ (d,A)::rest)) f)
    (idle : ¬ Visits pre d) (lt : x < d) :
    0 < movesOf [x] pre ∧ (d ≤ f x → 0 < movesOf [x] ((d,A)::rest)) := by
  obtain ⟨before,after⟩ := (legalPath_append ..).mp leg
  have off : run (fun _ => S) pre x ≠ S := by
    have h := (after.1.2 x lt).1
    rw [stationary idle] at h
    exact h
  constructor
  · apply fee
    exact Classical.byContradiction (fun h => off (stationary h _))
  · intro later
    apply fee
    apply Classical.byContradiction
    intro none
    have apart := stayApart (show x < f x by omega) after none
      (by rw [larger later before idle]; exact off)
    rw [← run_append] at apart
    exact apart (floor.same x).symm


private theorem individual (last : m.val+1=n) (good : Ready S T m (run (fun _ => S) xs))
    (floor : IsBottom (run (fun _ => S) xs) f)
    (leg : LegalPath (fun _ => S) xs) (x : Fin n) :
    2 ≤ movesOf [x] (xs ++ [(m,T)]) + (if f x = x then 1 else 0) := by
  rw [movesOf_append]
  by_cases endDisk : x = m
  · subst x
    have fixed : f m = m := by have := floor.le m; omega
    simp [fixed,movesOf]
  have small : x < m := by omega
  have seen : Visits xs x := by
    apply Classical.byContradiction
    exact fun h => (good.clear x small).1 (stationary h _)
  have paid := fee seen
  split
  · omega
  next notBottom =>
    have below := good.below last floor small
    have more : x < f x := by have := floor.le x; omega
    obtain ⟨pre,tail,Z,rfl,idle⟩ := firstCut (good.clear (f x) below).1
    have sides := splitFee leg floor idle more
    have both := sides.2 (Fin.le_refl _)
    rw [movesOf_append] at paid ⊢
    omega

private theorem countFees {ms : List (Move n p)} {ds : List (Fin n)}
    (lo : ∀ x, 2 ≤ movesOf [x] ms + (if f x = x then 1 else 0))
    (nd : ds.Nodup) :
    2*ds.length ≤ movesOf ds ms + (ds.filter (fun x => decide (f x = x))).length ∧
    (movesOf ds ms + (ds.filter (fun x => decide (f x = x))).length ≤ 2*ds.length →
       ∀ x ∈ ds, movesOf [x] ms + (if f x = x then 1 else 0) = 2) := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have head := lo a
    obtain ⟨lower,tight⟩ := ih (List.nodup_cons.mp nd).2
    have size : ((a::ds).filter (fun x => decide (f x = x))).length =
        (ds.filter (fun x => decide (f x = x))).length + (if f a = a then 1 else 0) := by
      by_cases h : f a = a <;> simp [h]
    rw [movesOf_cons ms a ds nd, List.length_cons,size]
    refine ⟨by omega,?_⟩
    intro upper x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · omega
    · exact tight (by omega) x rest

private theorem differentCount {A : Fin n → Prop} (c : Board n p)
    (inj : ∀ x, A x → ∀ y, A y → c x = c y → x = y)
    (off : ∀ x, A x → c x ≠ T) :
    count A + 1 ≤ p := by
  have distinct : (T :: (ranks A).map c).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨x,hx,e⟩ := List.mem_map.mp h
      exact off x (mem_ranks.mp hx) e
    · apply List.pairwise_map.mpr
      apply (ranks_sorted A).imp_of_mem
      intro x y hx hy lt eq
      have same := inj x (mem_ranks.mp hx) y (mem_ranks.mp hy) eq
      omega
  have cover := distinct.length_le_of_subset (l₂ := List.finRange p)
    (fun {_} _ => List.mem_finRange _)
  simpa only [List.length_cons,List.length_map,List.length_finRange,count] using cover

private theorem totals (last : m.val+1=n) (ne : S ≠ T) (good : Ready S T m (run (fun _ => S) xs))
    (floor : IsBottom (run (fun _ => S) xs) f)
    (leg : LegalPath (fun _ => S) xs)
    (len : xs.length + 1 + min n (p-1) = 2*n) :
    count (fun x => f x = x) = min n (p-1) ∧
    ∀ x, movesOf [x] (xs ++ [(m,T)]) + (if f x = x then 1 else 0) = 2 := by
  have upper := differentCount (A := fun x => f x = x) (T := T) (run (fun _ => S) xs)
    (fun _ hx _ hy eq => floor.inj hx hy eq) (by
      intro x _
      by_cases h : x = m
      · rw [h,good.source]; exact ne
      exact (good.clear x (by omega)).2)
  have disks := count_le (fun x => f x = x)
  have bound : movesOf (List.finRange n) (xs ++ [(m,T)]) ≤ (xs ++ [(m,T)]).length :=
    List.countP_le_length
  obtain ⟨lower,tight⟩ := countFees (individual last good floor leg) (List.nodup_finRange _)
  simp only [List.length_finRange, List.length_append, List.length_cons, List.length_nil] at lower tight bound
  have size : ((List.finRange n).filter (fun x => decide (f x = x))).length =
      count (fun x => f x = x) := by
    unfold count ranks
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [size] at lower tight
  exact ⟨by omega, fun x => tight (by omega) x (List.mem_finRange _)⟩


private theorem capacity {pre rest : List (Move n p)} {A : Fin p}
    (leg : LegalPath (fun _ => S) (pre ++ (d,A)::rest))
    (idle : ¬ Visits pre d)
    (floor : IsBottom (run (fun _ => S) (pre ++ (d,A)::rest)) f)
    (cost : ∀ x, movesOf [x] ((pre ++ (d,A)::rest) ++ [(m,T)]) +
      (if f x = x then 1 else 0) = 2) :
    count (Waiting f d) + 2 ≤ p := by
  obtain ⟨before,after⟩ := (legalPath_append ..).mp leg
  have step := after.1
  have single (x) (hx : Waiting f d x) : movesOf [x] pre = 1 := by
    obtain ⟨positive,later⟩ := splitFee leg floor idle hx.1
    have total := cost x
    rw [movesOf_append,movesOf_append] at total
    by_cases fixed : f x = x
    · rw [ite_eq_left fixed] at total
      omega
    · have extra := later (hx.2.resolve_left fixed)
      omega
  let b := run (fun _ => S) pre
  have distinct : (b d :: A :: (ranks (Waiting f d)).map b).Nodup := by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    refine ⟨fun h => ?_,fun h => ?_,?_⟩
    · rcases h with eq | h
      · exact step.1 eq
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      exact (step.2 x (mem_ranks.mp hx).1).1 eq
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      exact (step.2 x (mem_ranks.mp hx).1).2 eq
    · apply List.pairwise_map.mpr
      apply (ranks_sorted _).imp_of_mem
      intro x y hx hy lt eq
      have same := Grosu.one_move_unique before rfl eq
        (single x (mem_ranks.mp hx)) (single y (mem_ranks.mp hy))
      omega
  have len := distinct.length_le_of_subset (l₂ := List.finRange p)
    (fun {_} _ => List.mem_finRange _)
  simpa only [List.length_cons,List.length_map,List.length_finRange,count] using len

/-- Every bottom moves once and every other disk twice, counting the
largest disk's pivot. The claimed capacity holds at every bottom. -/
theorem necessary {P X : Fin (i+3)} {as : List (Move n (i+3))}
    (h : MetricHalf i P X m as) (hi : n ≤ start i 3) :
    Criterion P X m (run (fun _ => P) as) ∧
    ∀ x, movesOf [x] (as ++ [(m,X)]) +
      (if bottom (run (fun _ => P) as) x = x then 1 else 0) = 2 := by
  obtain ⟨leg,last⟩ := (legalPath_append ..).mp h.legal
  have ready : Ready P X m (run (fun _ => P) as) := by
    refine ⟨h.source,fun x hx => ?_⟩
    have clear := last.1.2 x hx
    simpa only [h.source] using clear
  have size := h.last
  have len : as.length + 1 + min n (i+3-1) = 2*n := by
    have := price (by omega) hi
    have := h.cost
    omega
  have floor := bottom_spec (run (fun _ => P) as)
  obtain ⟨used,fees⟩ := totals h.last h.ne ready floor leg len
  refine ⟨⟨ready,used,?_⟩,fees⟩
  intro d hd _
  obtain ⟨pre,tail,Z,rfl,idle⟩ := firstCut (ready.clear d hd).1
  exact capacity leg idle floor fees

end Hanoi.Replay.Short
