module

public import Schedule

@[expose] public section

/-!
# Pivot times of all midpoint columns

We retain the index of the actual first bottom in the active-word
certificate. The inner pivot can then be located without moving a
single physical action across another action. Time inequalities apply
to the original list of moves.
-/

namespace Hanoi.Replay.Timing
open Essential Propagation FirstSplit Arranged Budget Metric Coverage
  Schedule Bridge Joining Father Endpoints

set_option autoImplicit false

variable {n p i t r k : Nat}

def Marked (i t : Nat) (P X : Fin (i+3)) (m : Fin n)
    (xs : List (Move n (i+3))) : Prop :=
  let w := tower P X m xs
  ∃ d Y pre tail V, xs = pre ++ (d,Y)::tail ∧ (∀ z ∈ pre, z.1 < d) ∧
    pre.length < w.length ∧ Active i n (fun _ => True) w pre.length V ∧
    Pattern (read (w.take (pre.length+1))) (fun _ => True) P (2^(t-3)-1) 0 (pre.length+1) ∧
    (MetricHalf i P X m xs → ∃ b cs, b.bottom = d ∧
      Ordered (b::cs) n (t-2) (run (fun _ => P) xs) ∧ Timed t xs (b::cs))

def Row (i t : Nat) : Prop :=
  ∀ {n : Nat} {P X : Fin (i+3)} {m : Fin n} {xs : List (Move n (i+3))},
    Half i P X m xs → start i t ≤ n → n ≤ start i (t+1) → Marked i t P X m xs

theorem three (ht : 3 ≤ t) : Row 0 t := by
  intro n P X m xs h lo hi
  have large : 2 ≤ n := by rw [start] at lo; omega
  obtain ⟨d,Y,pre,tail,cut⟩ := Base.threeCut h large
  obtain ⟨V,lt,act,pat,_⟩ := Base.tightAt cut h ht lo hi
  refine ⟨d,Y,pre,tail,V,cut.eq,cut.early,lt,act,pat,?_⟩
  intro metric
  obtain ⟨cs,ord⟩ := Base.ordered (t := t-2) metric
    (by rw [show t-2+2 = t by omega]; exact lo)
    (by rw [show t-2+3 = t+1 by omega]; exact hi)
  have inds : cs.map Column.index = [0] := ord.indices
  obtain ⟨a,rfl,idx⟩ : ∃ a, cs = [a] ∧ a.index = 0 := by
    cases cs with
    | nil => simp at inds
    | cons a l =>
      simp at inds
      exact ⟨a,by rw [inds.2],inds.1⟩
  have mem : ∀ l, l ∈ a.disks ↔ l.val+1 < n := by
    simpa only [listed,List.flatMap_cons,List.flatMap_nil,List.append_nil] using ord.ranks
  have rank := cut.rank
  have largest := h.last
  obtain ⟨belongs,maximal,onPeg,_⟩ := ord.columns a List.mem_cons_self
  have bottom : a.bottom = d := by
    have := maximal d ((mem d).mpr (by omega))
    have := (mem _).mp belongs
    omega
  have dest : a.peg = Y := by
    rw [← onPeg d ((mem d).mpr (by omega)),cut.eq,run_append,run,
      run_stationary _ d _ (fun z hz eq => cut.idle ⟨z,hz,eq⟩)]
    simp [place]
  have below : ∀ z ∈ xs, z.1.val+1 < n := by
    intro z hz
    have diff : z.1 ≠ m := fun eq => h.idle ⟨z,hz,eq⟩
    omega
  have len : a.disks.length = n-1 := by
    have l := congrArg List.length (Endpoints.ranks ord)
    simpa [listed] using l
  have cost : (xs.filter (fun z => decide (z.1 ∈ a.disks))).length =
      distance a.index a.disks.length := by
    rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true ((mem _).mpr (below z hz))),
      idx,len]
    have eq := metric.cost
    have price : distance 0 n = 2*distance 0 (n-1)+1 :=
      (congrArg (distance 0) (show n = (n-1)+1 by omega)).trans (Base.price _)
    omega
  refine ⟨a,[],bottom,ord,fun z hz => ?_,fun _ => by simp⟩
  obtain rfl := List.mem_singleton.mp hz
  apply fromSplit (pre := pre) (tail := tail) _ _ _ _ cost
  · rw [bottom,dest]
    exact cut.eq
  · rw [bottom]
    exact cut.early
  · rw [bottom]
    exact cut.idle
  · intro z hz big
    have := below z hz
    omega

theorem firstLeast {c : Board n p} {b : Column n p} {cs : List (Column n p)}
    (ord : Ordered (b::cs) n t c) {z : Column n p} (hz : z ∈ b::cs) :
    b.bottom ≤ z.bottom := by
  rcases List.mem_cons.mp hz with rfl | h
  · exact Fin.le_refl _
  have cross := (List.pairwise_append.mp
    (show (b.disks ++ listed cs).Pairwise (· < ·) from ord.sorted)).2.2
  have hd : z.bottom ∈ listed cs := List.mem_flatMap.mpr ⟨z,h,(ord.columns z hz).1⟩
  exact Fin.le_of_lt (cross _ (ord.columns b List.mem_cons_self).1 _ hd)

theorem next {P X Y : Fin (i+4)} {m d : Fin (r+k)}
    {xs pre tail : List (Move (r+k) (i+4))} (row : Row i t) (ht : 3 ≤ t)
    (h : Half (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : r = d.val+1)
    (lo : start (i+1) t ≤ r+k) (hi : r+k ≤ start (i+1) (t+1)) :
    Marked (i+1) t P X m xs := by
  have previous : Level (i+1) (t-1) := Global.levels (t := t-1) (by omega) (i+1)
  obtain ⟨low,highBound,innerLo,innerHi⟩ := cells ht lo hi cut size
  obtain ⟨j,ys,inner⟩ := cut.upperHalf h size
  obtain ⟨e,Z,l,w,V,pivot,early,lt,active,pattern,inside⟩ := row inner.half innerLo innerHi
  obtain ⟨U,act,off⟩ := Lift.active inner active
  have seen := Lift.pattern inner cut.source.symm pattern
  have alignedLength : l.length < (innerWord r P X m xs).length := by
    rw [innerWord,← inner.fullWord,List.length_map]
    exact lt
  obtain ⟨A,a,B,c,zs,joint⟩ := Joining.make (j := l.length) (U := U) h cut size alignedLength
    (by simpa only [Nat.add_sub_cancel_left,innerWord] using act)
  have len : pre.length < (tower P X m xs).length := by
    rw [tower,length_word,cut.eq]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨d,Y,pre,tail,_,cut.eq,cut.early,len,joint.witness,
    Father.early previous ht lo hi h cut size, ?_⟩
  intro metric
  obtain ⟨home,stop⟩ := Global.settle previous ht lo hi h cut size joint act off seen metric
  obtain ⟨upper,cost,_⟩ := Halves.afterHome metric cut size inner home
  obtain ⟨b,cs,bottom,ord,time⟩ := inside upper
  have arranged := Columns.prepend ord (by omega) (by have := j.isLt; omega)
    (u := r) (final := run (fun _ => P) xs) (Y := Y)
    (by rw [show t-2+1 = t-1 by omega]; exact low)
    (by rw [show t-2+2 = t by omega]; exact highBound)
    home (liftPeg Y) (fun z _ => inner.finish z)
  have moved := time.lift inner.moves
  refine ⟨_,_,?_,arranged,?_,?_⟩
  · apply Fin.ext
    change r-1 = d.val
    omega
  · exact List.forall_mem_cons.mpr ⟨Schedule.front cut size inner cost (by omega),moved.groups⟩
  · intro level
    have late := stop.resolve_left (by omega)
    refine List.pairwise_cons.mpr ⟨?_,moved.locks level⟩
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    have larger := firstLeast ord hq
    have split : xs ++ [(m,X)] = (pre ++ A) ++ a :: B := by
      rw [cut_eq cut,joint.interval,List.append_assoc]
    apply List.Pairwise.sublist (List.sublist_append_left xs [(m,X)])
    apply Schedule.freeze split
    · intro x hx
      have := earlyRanks cut size inner joint pivot early x hx
      change x.1.val < r+q.bottom.val
      omega
    · intro x hx mem
      exact late x.1 (small.mp mem) ⟨x,hx,rfl⟩

theorem rows (ht : 3 ≤ t) (i : Nat) : Row i t := by
  induction i with
  | zero => exact three ht
  | succ i row =>
    intro n P X m xs h lo hi
    have enoughDisks := Global.enough (by omega) lo
    obtain ⟨d,Y,pre,tail,cut⟩ := h.firstCut (by have := h.last; omega)
    have room : ∃ r k, n = r + k ∧ r = d.val+1 :=
      ⟨d.val+1,n-(d.val+1),by omega,rfl⟩
    obtain ⟨r,k,eq,size⟩ := room
    subst n
    exact next row ht h cut size lo hi

/-- All time inequalities hold on the original half list, which ends
immediately before the largest disk moves. -/
theorem half {P X : Fin (i+3)} {m : Fin n} {xs : List (Move n (i+3))}
    (ht : 3 ≤ t) (lo : start i t ≤ n) (hi : n ≤ start i (t+1))
    (h : MetricHalf i P X m xs) :
    ∃ cs, Ordered cs n (t-2) (run (fun _ => P) xs) ∧
      Exact cs P X (run (fun _ => P) xs) ∧ Timed t xs cs := by
  have tight := Halves.tight h (Global.enough (by omega) lo)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,done⟩ := rows ht i tight lo hi
  obtain ⟨_,_,_,ord,time⟩ := done h
  exact ⟨_,ord,exactColumns h lo hi ht ord,time⟩

end Hanoi.Replay.Timing
