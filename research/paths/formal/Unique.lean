module

public import Converse

@[expose] public section

/-!
# Uniqueness of an endpoint code

A board fixes the peg of the first rank in every successive column,
then the fibre at that peg fixes the size. Conversely the ordered
sizes and labels determine all ranks below the pivot. The two
derivations work even if the levels differ at a cell boundary.
-/

namespace Hanoi.Replay.Converse
open Essential Budget Propagation FirstSplit Metric Arranged Endpoints

set_option autoImplicit false

variable {n p t j : Nat} {P X : Fin p} {m : Fin n}
  {a b : Board n p} {cs ds : List (Column n p)}

private theorem no_repeats {l r : List (Column n p)} {z : Column n p}
    (ord : Ordered (l ++ z :: r) n t a) : z.disks.Nodup := by
  have asc := ord.sorted
  have shape : listed (l ++ z :: r) = listed l ++ (z.disks ++ listed r) := by simp [listed]
  rw [shape] at asc
  have part := (List.pairwise_append.mp (List.pairwise_append.mp asc).2.1).1
  exact part.imp Fin.ne_of_lt

private theorem next_equal {l r s : List (Column n p)} {u v : Column n p}
    (ha : Ordered (l ++ u :: r) n t a) (ea : Exact (l ++ u :: r) P X a)
    (hb : Ordered (l ++ v :: s) n j b) (eb : Exact (l ++ v :: s) P X b)
    (agree : code (l ++ u :: r) = code (l ++ v :: s) ∨ a = b) :
    u = v := by
  have hu : u ∈ l ++ u :: r := by simp
  have hv : v ∈ l ++ v :: s := by simp
  obtain ⟨bu,gu,_⟩ := ha.columns u hu
  obtain ⟨bv,gv,_⟩ := hb.columns v hv
  have indices := ha.indices.trans hb.indices.symm
  simp only [List.map_append, List.map_cons] at indices
  have index := (List.cons.inj (List.append_cancel_left indices)).1
  have pair : u.peg = v.peg ∧ u.disks.length = v.disks.length := by
    rcases agree with h | rfl
    · simp only [code, List.map_append, List.map_cons] at h
      exact Prod.mk.inj (List.cons.inj (List.append_cancel_left h)).1
    have low := ((ea.interval l u r rfl u.bottom).mp bu).1
    have pu := List.length_pos_of_mem bu
    have pv := List.length_pos_of_mem bv
    let d : Fin n := ⟨(listed l).length, by omega⟩
    have du := (ea.interval l u r rfl d).mpr (by simp only [d]; omega)
    have dv := (eb.interval l v s rfl d).mpr (by simp only [d]; omega)
    have tag := ((ea.fibres u hu d).mp du).symm.trans ((eb.fibres v hv d).mp dv)
    have same (e : Fin n) : e ∈ u.disks ↔ e ∈ v.disks := by
      rw [ea.fibres u hu, eb.fibres v hv, tag]
    exact ⟨tag,Nat.le_antisymm
      ((no_repeats ha).length_le_of_subset (fun {e} => (same e).mp))
      ((no_repeats hb).length_le_of_subset (fun {e} => (same e).mpr))⟩
  have eq : u.disks.map Fin.val = v.disks.map Fin.val := by
    rw [ea.order l u r rfl, eb.order l v s rfl, pair.2]
  have disks : u.disks = v.disks := by
    have len := pair.2
    refine List.ext_getElem len ?_
    intro i hi hj
    apply Fin.ext
    have val := congrArg (fun xs : List Nat => xs[i]?) eq
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] using val
  have bottom : u.bottom = v.bottom :=
    Fin.le_antisymm (gv _ (disks ▸ bu)) (gu _ (disks.symm ▸ bv))
  cases u
  cases v
  exact Column.mk.injEq .. |>.mpr ⟨pair.1,bottom,disks,index⟩

private theorem suffixes {l r s : List (Column n p)}
    (ha : Ordered (l ++ r) n t a) (ea : Exact (l ++ r) P X a)
    (hb : Ordered (l ++ s) n j b) (eb : Exact (l ++ s) P X b)
    (agree : code (l ++ r) = code (l ++ s) ∨ a = b) :
    r = s := by
  have len : r.length = s.length := by
    have h := congrArg List.length (ha.indices.trans hb.indices.symm)
    simpa only [List.length_map,List.length_append,Nat.add_right_inj] using h
  induction r generalizing l s with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons u r ih =>
    cases s with
    | nil => simp at len
    | cons v s =>
      have head := next_equal ha ea hb eb agree
      subst v
      apply congrArg (List.cons u)
      apply ih (l := l ++ [u])
      all_goals first
        | exact Nat.succ.inj len
        | simp only [List.append_assoc,List.singleton_append]; assumption

/-- Either a common physical board or a common peg-and-size code
determines the entire column list, including bottom ranks. -/
theorem uniqueColumns (ha : Ordered cs n t a) (ea : Exact cs P X a)
    (hb : Ordered ds n j b) (eb : Exact ds P X b) (agree : code cs = code ds ∨ a = b) :
    cs = ds := suffixes (l := []) ha ea hb eb agree

/-- Equality of encoded lists is equivalent to equality of pre-pivot
boards. Only the position of the largest disk must be supplied outside
the columns. -/
theorem sameCodes (ha : Ordered cs n t a) (ea : Exact cs P X a)
    (hb : Ordered ds n j b) (eb : Exact ds P X b)
    (last : m.val+1 = n) (am : a m = P) (bm : b m = P) :
    code cs = code ds ↔ a = b := by
  constructor
  · intro eq
    have same := uniqueColumns ha ea hb eb (.inl eq)
    subst ds
    funext d
    by_cases dm : d = m
    · exact dm ▸ am.trans bm.symm
    obtain ⟨z,hz,hd⟩ := List.mem_flatMap.mp ((ha.ranks d).mpr (by omega))
    exact ((ea.fibres z hz d).mp hd).trans ((eb.fibres z hz d).mp hd).symm
  · exact fun eq => congrArg code (uniqueColumns ha ea hb eb (.inr eq))

end Hanoi.Replay.Converse
