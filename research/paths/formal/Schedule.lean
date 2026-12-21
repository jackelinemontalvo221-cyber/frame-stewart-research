module

public import Main

@[expose] public section

/-!
# Properties of a schedule on the physical list of moves

Disk ranks are zero-based. No move of a later group may land on an
earlier group's peg. The bottom disk moves once and its move precedes
any larger one. At level four or higher, as soon as a later bottom
(or any larger disk) moves, no disk of an earlier group moves again.
-/

namespace Hanoi.Replay.Schedule
open Essential Propagation FirstSplit Arranged Budget Columns Metric Coverage

set_option autoImplicit false

variable {n p i t r k : Nat} {xs : List (Move n p)} {a b : Column n p}

structure About (xs : List (Move n p)) (a : Column n p) : Prop where
  once : xs.filter (fun z => decide (z.1 = a.bottom)) = [(a.bottom,a.peg)]
  pivot : xs.Pairwise (fun x y => y.1 = a.bottom → x.1 < a.bottom)
  off : ∀ z ∈ xs, a.bottom < z.1 → z.2 ≠ a.peg
  price : (xs.filter (fun z => decide (z.1 ∈ a.disks))).length =
    distance a.index a.disks.length

def Before (xs : List (Move n p)) (a b : Column n p) : Prop :=
  xs.Pairwise (fun x y => b.bottom ≤ x.1 → y.1 ∉ a.disks)

structure Timed (t : Nat) (xs : List (Move n p)) (cs : List (Column n p)) : Prop where
  groups : ∀ a ∈ cs, About xs a
  locks : 4 ≤ t → cs.Pairwise (Before xs)

private theorem universal {α : Type} {R : α → α → Prop} {l : List α}
    (h : ∀ x ∈ l, ∀ y ∈ l, R x y) : l.Pairwise R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (fun z hz => h a List.mem_cons_self z (List.mem_cons_of_mem _ hz))
      (ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))

/-- The early and idle conditions in the split identify the one pivot. -/
theorem fromSplit {pre tail : List (Move n p)}
    (eq : xs = pre ++ (a.bottom,a.peg)::tail)
    (early : ∀ z ∈ pre, z.1 < a.bottom) (idle : ¬ Visits tail a.bottom)
    (off : ∀ z ∈ xs, a.bottom < z.1 → z.2 ≠ a.peg)
    (cost : (xs.filter (fun z => decide (z.1 ∈ a.disks))).length =
      distance a.index a.disks.length) : About xs a := by
  refine ⟨?_,?_,off,cost⟩
  · have first : pre.filter (fun z => decide (z.1 = a.bottom)) = [] :=
      List.filter_eq_nil_iff.mpr (fun z hz e => Fin.ne_of_lt (early z hz) (of_decide_eq_true e))
    have last : tail.filter (fun z => decide (z.1 = a.bottom)) = [] :=
      List.filter_eq_nil_iff.mpr (fun z hz e => idle ⟨z,hz,of_decide_eq_true e⟩)
    rw [eq,List.filter_append,first,List.filter_cons,last]
    simp
  · rw [eq,List.pairwise_append,List.pairwise_cons]
    refine ⟨?_,⟨fun y hy eq => (idle ⟨y,hy,eq⟩).elim,?_⟩,fun z hz _ _ _ => early z hz⟩
    · exact universal (fun x hx _ _ _ => early x hx)
    · exact universal (fun _ _ y hy eq => (idle ⟨y,hy,eq⟩).elim)

/-- If a pair condition can fail only for two retained actions,
it suffices to check the projection. -/
private theorem restore {R : Move n p → Move n p → Prop}
    {f : Move n p → Bool} (kept : (xs.filter f).Pairwise R)
    (missing : ∀ x y, (f x = true → f y = true → R x y) → R x y) :
    xs.Pairwise R :=
  (List.pairwise_filter.mp kept).imp (fun {x y} => missing x y)

section Lift

variable {Y : Fin (i+4)} {ys : List (Move k (i+3))}
  {xs : List (Move (r+k) (i+4))} {a b : Column k (i+3)}
  {cs : List (Column k (i+3))}

theorem moveOf (eq : ys.map (liftMove r Y) = xs.filter (fun z => decide (r ≤ z.1.val)))
    {z : Move (r+k) (i+4)} (hz : z ∈ xs) (ge : r ≤ z.1.val) :
    ∃ y ∈ ys, liftMove r Y y = z := by
  apply List.mem_map.mp
  rw [eq]
  exact List.mem_filter.mpr ⟨hz,decide_eq_true ge⟩

theorem mem_shift {z : Fin (r+k)} :
    z ∈ (shift r (liftPeg Y) a).disks ↔ ∃ u ∈ a.disks, Fin.natAdd r u = z :=
  List.mem_map

theorem in_shift {z : Fin k} :
    Fin.natAdd r z ∈ (shift r (liftPeg Y) a).disks ↔ z ∈ a.disks := by
  rw [mem_shift]
  constructor
  · rintro ⟨u,hu,eq⟩
    have same : u = z := by
      have val : r + u.val = r + z.val := congrArg Fin.val eq
      omega
    exact same ▸ hu
  · exact fun h => ⟨_,h,rfl⟩

private theorem filter_shift (eq : ys.map (liftMove r Y) = xs.filter (fun z => decide (r ≤ z.1.val)))
    (f : Move (r+k) (i+4) → Bool) (large : ∀ z, f z = true → r ≤ z.1.val) :
    xs.filter f = (ys.filter (f ∘ liftMove r Y)).map (liftMove r Y) := by
  rw [← List.filter_map,eq,List.filter_filter]
  apply List.filter_congr
  intro z _
  by_cases b : f z = true
  · simp [b,large z b]
  · simp [b]

theorem About.lift (h : About ys a)
    (eq : ys.map (liftMove r Y) = xs.filter (fun z => decide (r ≤ z.1.val))) :
    About xs (shift r (liftPeg Y) a) := by
  constructor
  · change xs.filter (fun z => decide (z.1 = Fin.natAdd r a.bottom)) = _
    rw [filter_shift eq _ (by intro z hz; rw [of_decide_eq_true hz]; exact Nat.le_add_right ..)]
    have same : (fun z : Move (r+k) (i+4) => decide (z.1 = Fin.natAdd r a.bottom)) ∘
        liftMove r Y = (fun z => decide (z.1 = a.bottom)) := by
      funext z
      simp [Function.comp,liftMove,Fin.ext_iff]
    rw [same,h.once]
    rfl
  · change xs.Pairwise (fun x y => y.1 = Fin.natAdd r a.bottom → x.1 < Fin.natAdd r a.bottom)
    apply restore (f := fun z => decide (r ≤ z.1.val))
    · rw [← eq,List.pairwise_map]
      refine h.pivot.imp (fun {x y} rel same => ?_)
      have val : r+y.1.val = r+a.bottom.val := congrArg Fin.val same
      have := rel (by omega)
      change r+x.1.val < r+a.bottom.val
      omega
    · intro x y rel same
      by_cases ge : r ≤ x.1.val
      · exact rel (decide_eq_true ge) (decide_eq_true (by rw [same]; exact Nat.le_add_right ..)) same
      · change x.1.val < r + a.bottom.val
        omega
  · intro z hz gt
    change r+a.bottom.val < z.1.val at gt
    obtain ⟨y,hy,rfl⟩ := moveOf eq hz (by omega)
    change r+a.bottom.val < r+y.1.val at gt
    exact fun same => h.off y hy (by omega) (lift_inj Y same)
  · rw [filter_shift eq _ (by
      intro z hz
      obtain ⟨l,_,hl⟩ := mem_shift.mp (of_decide_eq_true hz)
      rw [← hl]
      exact Nat.le_add_right ..),List.length_map]
    have same : (fun z : Move (r+k) (i+4) => decide (z.1 ∈ (shift r (liftPeg Y) a).disks)) ∘
        liftMove r Y = (fun z => decide (z.1 ∈ a.disks)) := by
      funext z
      simp only [Function.comp_apply,liftMove,in_shift]
    rw [same,h.price]
    simp [shift,recode]

theorem Before.lift (h : Before ys a b)
    (eq : ys.map (liftMove r Y) = xs.filter (fun z => decide (r ≤ z.1.val))) :
    Before xs (shift r (liftPeg Y) a) (shift r (liftPeg Y) b) := by
  apply restore (f := fun z => decide (r ≤ z.1.val))
  · rw [← eq,List.pairwise_map]
    refine List.Pairwise.imp (R := fun x y : Move k (i+3) => b.bottom ≤ x.1 → y.1 ∉ a.disks)
      (fun {x y} rel ge mem => ?_) h
    change r+b.bottom.val ≤ r+x.1.val at ge
    exact rel (by omega) (in_shift.mp mem)
  · intro x y rel ge mem
    have g : r+b.bottom.val ≤ x.1.val := ge
    obtain ⟨l,_,hl⟩ := mem_shift.mp mem
    exact rel (decide_eq_true (by omega)) (decide_eq_true
      (by rw [← hl]; exact Nat.le_add_right ..)) ge mem

theorem Timed.lift (h : Timed t ys cs)
    (eq : ys.map (liftMove r Y) = xs.filter (fun z => decide (r ≤ z.1.val))) :
    Timed t xs (cs.map (shift r (liftPeg Y))) := by
  constructor
  · intro b hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    exact (h.groups z hz).lift eq
  · intro level
    exact (h.locks level).map _ (fun _ _ rel => rel.lift eq)

end Lift

section Front

variable {P X Y : Fin (i+4)} {m d : Fin (r+k)} {j : Fin k}
  {xs pre tail : List (Move (r+k) (i+4))} {ys : List (Move k (i+3))}

theorem small {u v z : Nat} {p : Nat} {Y : Fin p} {pos : 0 < u} {l : Fin (u+v)} :
    l ∈ (first z v Y pos).disks ↔ l.val < u := by
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact a.isLt
  · intro h
    exact List.mem_map.mpr ⟨⟨l.val,h⟩, List.mem_finRange _, Fin.ext rfl⟩

theorem front (cut : Cut i P X Y m d xs pre tail)
    (size : r = d.val+1) (inner : Inner i r P X Y m j xs ys)
    (cost : (trim r xs).length = distance (i+1) r) (pos : 0 < r) :
    About xs (first (i+1) k Y pos) := by
  have eq : (first (i+1) k Y pos).bottom = d := by
    apply Fin.ext
    change r-1 = d.val
    omega
  apply fromSplit (pre := pre) (tail := tail)
  · rw [eq]
    exact cut.eq
  · rw [eq]
    exact cut.early
  · rw [eq]
    exact cut.idle
  · intro z hz gt
    rw [eq] at gt
    obtain ⟨y,_,rfl⟩ := moveOf inner.moves hz (by omega)
    exact lift_off Y _
  · have same : xs.filter (fun z => decide (z.1 ∈ (first (i+1) k Y pos).disks)) =
        outer r xs := by
      apply List.filter_congr
      intro z _
      simp only [small]
    rw [same,← trim_length,cost]
    simp [first]

/-- A cut on the original list separating the low moves from the
first action with high rank gives every required pairwise constraint. -/
theorem freeze {xs before after : List (Move n p)} {a b : Column n p}
    (eq : xs = before ++ after)
    (earlier : ∀ z ∈ before, z.1 < b.bottom)
    (later : ∀ z ∈ after, z.1 ∉ a.disks) : Before xs a b := by
  rw [Before,eq,List.pairwise_append]
  exact ⟨universal (fun x hx _ _ h => (Fin.not_le.mpr (earlier x hx) h).elim),
    universal (fun _ _ y hy _ => later y hy),
    fun _ _ y hy _ => later y hy⟩

/-- Compare the clocks of two descriptions of the same filtered prefix. -/
theorem samePrefix {α : Type} {a b c d : List α} (eq : a ++ b = c ++ d)
    (len : c.length = a.length) : a = c := List.append_inj_left eq len.symm

theorem earlyRanks {A B : List (Move (r+k) (i+4))} {a : Move (r+k) (i+4)}
    {c : Board (r+k) (i+4)} {zs : List (Move (r+k) (i+4))} {U : Word (i+4)}
    {e : Fin k} {Z : Fin (i+3)} {l w : List (Move k (i+3))}
    (cut : Cut i P X Y m d xs pre tail) (size : r = d.val+1)
    (inner : Inner i r P X Y m j xs ys)
    (joint : Joining.Joint i (r+k) r l.length P X Y m d xs pre tail A a B c zs U)
    (pivot : ys = l ++ (e,Z)::w) (early : ∀ y ∈ l, y.1 < e) :
    ∀ z ∈ pre ++ A, z.1.val < r + e.val := by
  let f : Move (r+k) (i+4) → Bool := fun z => decide (r ≤ z.1.val)
  have no : pre.filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz g
    have := cut.early z hz
    have : r ≤ z.1.val := of_decide_eq_true g
    omega
  have clock : (A.filter f).length = l.length := by
    simpa only [high_length,List.countP_eq_length_filter] using joint.clock
  have parts : (pre ++ A) ++ a :: B = xs ++ [(m,X)] := by
    rw [List.append_assoc,← joint.interval,← Joining.cut_eq cut]
  have lists := congrArg (List.filter f) parts
  rw [List.filter_append,List.filter_append,List.filter_append,no,List.nil_append,
    show xs.filter f = _ from inner.moves.symm,pivot,List.map_append] at lists
  rw [List.append_assoc] at lists
  have first : A.filter f = l.map (liftMove r Y) :=
    samePrefix lists (by rw [List.length_map,clock])
  intro z hz
  by_cases big : r ≤ z.1.val
  · have mem : z ∈ (pre ++ A).filter f := List.mem_filter.mpr ⟨hz,decide_eq_true big⟩
    rw [List.filter_append,no,List.nil_append,first] at mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    have := early y hy
    change r+y.1.val < r+e.val
    omega
  · omega

end Front





end Hanoi.Replay.Schedule
