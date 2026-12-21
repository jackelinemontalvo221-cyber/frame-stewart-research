module

public import Shuffle
public import ShortLower

@[expose] public section

/-!
# Omitted-peg blocks of early actions

For a minimum evacuation in level t on i+4 pegs, select the first
column, with u disks and destination Y. Cut after the last action of
this column. All high actions up to the cut, read as an edge word,
admit a partition into at most

  t - 2 + 1{u > start (i+1) (t-1)}

nonempty consecutive blocks, each omitting some peg other than Y.
The proof first bounds the blocks seen while playing an evacuation
outward, then reverses the exact physical suffix of the low transfer.
Only necessity is proved here.
-/

namespace Hanoi.Replay.Early
open Essential Propagation FirstSplit Metric Shuffle

set_option autoImplicit false

variable {n p i t u r : Nat}

/-- At most t nonempty consecutive blocks, each omitting some peg
other than the excluded peg P. -/
def Sparse (P : Fin p) (t : Nat) (W : Word p) : Prop :=
  ∃ bs : List (Word p), bs.flatten = W ∧ bs.length ≤ t ∧
    ∀ b ∈ bs, b ≠ [] ∧ ∃ Z, Z ≠ P ∧ Avoids Z b

section Words

variable {P Z : Fin p} {W V : Word p}

theorem Sparse.nil (P : Fin p) (t : Nat) : Sparse P t [] :=
  ⟨[],rfl,Nat.zero_le _,by simp⟩

theorem Sparse.one (off : Avoids Z W) (ne : Z ≠ P) : Sparse P 1 W := by
  by_cases empty : W = []
  · rw [empty]; exact .nil _ _
  exact ⟨[W],by simp,Nat.le_refl _,fun b hb => List.mem_singleton.mp hb ▸
    ⟨empty,Z,ne,off⟩⟩

theorem Sparse.weaken (h : Sparse P t W) (b : t ≤ r) : Sparse P r W := by
  obtain ⟨bs,eq,len,miss⟩ := h
  exact ⟨bs,eq,Nat.le_trans len b,miss⟩

theorem Sparse.append (h : Sparse P t W) (g : Sparse P r V) :
    Sparse P (t+r) (W ++ V) := by
  obtain ⟨bs,rfl,l,b⟩ := h
  obtain ⟨cs,rfl,k,c⟩ := g
  exact ⟨bs ++ cs,List.flatten_append,by rw [List.length_append]; omega,
    fun z hz => (List.mem_append.mp hz).elim (b z) (c z)⟩

theorem Sparse.reverse (h : Sparse P t W) : Sparse P t W.reverse := by
  obtain ⟨bs,rfl,len,miss⟩ := h
  refine ⟨(bs.map List.reverse).reverse,List.reverse_flatten.symm,by simpa using len,?_⟩
  intro b hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
  obtain ⟨pos,Z,ne,off⟩ := miss _ hz
  exact ⟨by simpa using pos,Z,ne,off.reverse⟩

end Words

variable {xs : List (Move n p)}

/-- A projected occurrence determines an actual occurrence and the
two actual lists on its sides. -/
private theorem splitTrim {d : Fin u} {Z : Fin p} {pre tail : List (Move u p)}
    (hu : u ≤ n) (eq : trim u xs = pre ++ (d,Z) :: tail) :
    ∃ A B, xs = A ++ (Fin.castLE hu d,Z) :: B ∧ trim u A = pre ∧ trim u B = tail := by
  induction xs generalizing pre with
  | nil => simp [trim] at eq
  | cons x xs ih =>
    by_cases keep : x.1.val < u
    · rw [trim_keep keep] at eq
      cases pre with
      | nil =>
        obtain ⟨same,endEq⟩ := List.cons.inj eq
        obtain ⟨rank,peg⟩ := Prod.mk.inj same
        have orig : x = (Fin.castLE hu d,Z) := Prod.ext
          (Fin.ext (congrArg (@Fin.val u) rank)) peg
        exact ⟨[],xs,by rw [orig]; rfl,rfl,endEq⟩
      | cons z pre =>
        obtain ⟨first,rest⟩ := List.cons.inj eq
        obtain ⟨A,B,rfl,before,after⟩ := ih rest
        exact ⟨x::A,B,rfl,by rw [trim_keep keep,before,first],after⟩
    · rw [trim_drop keep] at eq
      obtain ⟨A,B,rfl,before,after⟩ := ih eq
      exact ⟨x::A,B,rfl,by rw [trim_drop keep,before],after⟩

private theorem nested (hr : r ≤ u) (xs : List (Move n p)) :
    trim r (trim u xs) = trim r xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases low : x.1.val < u
    · rw [trim_keep low]
      by_cases small : x.1.val < r
      · rw [trim_keep (a := ((⟨x.1.val,low⟩ : Fin u),x.2)) (u := r) small,trim_keep small,ih]
      · rw [trim_drop (a := ((⟨x.1.val,low⟩ : Fin u),x.2)) (u := r) small,trim_drop small,ih]
    · rw [trim_drop low,trim_drop (show ¬ x.1.val < r by omega),ih]

private theorem equal_high (hr : r ≤ u) (c : Board n p)
    (early : ∀ a ∈ xs, a.1.val < u → a.1.val < r) : high u c xs = high r c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have same := ih (place c x.1 x.2) (fun a ha => early a (List.mem_cons_of_mem _ ha))
    have both : x.1.val < r ↔ x.1.val < u := by have := early x List.mem_cons_self; omega
    simp only [high,same,both]

/-- Empty or beginning with a low move. This is the reverse of a
forward segment cut immediately after a low move. -/
def Begins (u : Nat) (xs : List (Move n p)) : Prop :=
  ∀ x rest, xs = x::rest → x.1.val < u

private theorem full_count {A : Fin u → Prop} (size : count A = u) (d : Fin u) : A d := by
  apply Classical.byContradiction
  intro no
  have cap := count_le (fun i => A i ∨ i=d)
  rw [count_add (A := A) (B := fun i => i=d) (fun i hi eq => no (eq ▸ hi)),count_one,size] at cap
  omega

section Tower

variable {P X : Fin (i+4)} {m : Fin u} {c : Board n (i+4)}
  {zs : List (Move n (i+4))}

/-- The number of available omitted-peg blocks of the reverse record. -/
def allowance (i s u : Nat) := s-1 + if start i s < u then 1 else 0

private theorem base (hu : u ≤ n) (legal : LegalPath c zs)
    (home : ∀ d : Fin n, d.val < u → c d = P) (first : Begins u zs)
    (half : MetricHalf (i+1) P X m (trim u zs))
    (hi : u ≤ start (i+1) 3) :
    Sparse P (allowance (i+1) 2 u) (high u c zs) := by
  cases zs with
  | nil => exact .nil _ _
  | cons z zs =>
    obtain ⟨d,Z⟩ := z
    have small : d.val < u := first _ _ rfl
    let f : Fin u := ⟨d.val,small⟩
    have off : Z ≠ P := fun eq => legal.1.1 ((home d small).trans eq.symm)
    have marked : place c d Z d = Z := by simp [place]
    simp only [high,small,ite_true]
    by_cases leave : Visits zs d
    · obtain ⟨A,V,B,rfl,fixed⟩ := first_disk_move d zs leave
      have lowZ : (d,Z).1.val < u := small
      have lowV : (d,V).1.val < u := small
      rw [trim_keep lowZ,trim_append,trim_keep lowV] at half
      have dm : f ≠ m := fun eq => half.idle ⟨_,List.mem_cons_self,eq⟩
      have last := half.last
      obtain ⟨ready,fees⟩ := Short.necessary half hi
      have cost := fees f
      have step (D : Fin (i+4)) (ls : List (Move u (i+4))) :
          movesOf [f] ((f,D)::ls) = movesOf [f] ls+1 := by simp [movesOf]
      rw [movesOf_append,step,movesOf_append,step] at cost
      have stays : ¬ Visits (trim u B) f := by
        rintro ⟨z,hz,eq⟩
        have add : 0 < movesOf [f] (trim u B) :=
          List.countP_pos_iff.mpr ⟨z,hz,by simp [eq]⟩
        omega
      have extra : start (i+1) 2 < u := by
        apply Nat.lt_of_not_ge
        intro low
        rw [Base.startTwo] at low
        have all := ready.used
        rw [Nat.min_eq_left (by omega)] at all
        rw [ite_eq_left (full_count all f)] at cost
        omega
      have avoid : V ≠ P := by
        have clear := (ready.toReady.clear f (by omega)).1
        simp only [run,run_append] at clear
        rw [run_stationary _ f (trim u B) (fun z hz e => stays ⟨z,hz,e⟩)] at clear
        simpa [place,f] using clear
      have left := (legalPath_append ..).mp legal.2
      have one := locked (r := u) d (by omega) _ _ left.1
        (fun ⟨z,hz,e⟩ => fixed z hz e)
      have two := locked (r := u) d (by omega) _ _ left.2.2
        (fun visit => stays ((trim_visits hu B f).mpr visit))
      rw [marked] at one
      simp only [place,ite_true] at two
      rw [high_append,high,ite_eq_left lowV,allowance,ite_eq_left extra]
      exact (Sparse.one one off).append (.one two avoid)
    · have all := locked (r := u) d (by omega) _ _ legal.2 leave
      rw [marked] at all
      exact (Sparse.one all off).weaken (by unfold allowance; omega)

/-- Insert arbitrary larger moves into a minimum evacuation starting
from P. Once the first small move has been made, their chronological
word admits the sharp necessary omission bound. -/
theorem compressed (level : 2 ≤ t) (hu : u ≤ n) (legal : LegalPath c zs)
    (home : ∀ d : Fin n, d.val < u → c d = P) (first : Begins u zs)
    (half : MetricHalf (i+1) P X m (trim u zs))
    (lo : start (i+1) t ≤ u) (hi : u ≤ start (i+1) (t+1)) :
    Sparse P (allowance (i+1) t u) (high u c zs) := by
  induction level generalizing u X m zs with
  | refl => exact base hu legal home first half hi
  | @step s hs ih =>
    change 2 ≤ s at hs
    have room := Global.enough (by omega) lo
    have tight := Halves.tight half room
    obtain ⟨d,Y,pre,tail,cut⟩ := tight.firstCut (by have := half.last; omega)
    obtain ⟨low,up,inner,_⟩ := cut.cells lo hi
    obtain ⟨A,B,rfl,headEq,tailEq⟩ := splitTrim hu cut.eq
    have dSmall : (Fin.castLE hu d,Y).1.val < u := d.isLt
    have earlier (z : Move n (i+4)) (hz : z ∈ A) (hz' : z.1.val < u) :
        z.1.val < d.val+1 := by
      have seen : (⟨z.1.val,hz'⟩,z.2) ∈ trim u A :=
        List.mem_filterMap.mpr ⟨z,hz,by simp [hz']⟩
      rw [headEq] at seen
      exact Nat.lt_succ_of_lt (cut.early _ seen)
    obtain ⟨child,_⟩ := Halves.firstHalf ((legalPath_append ..).mp half.legal).1 cut
    rw [← headEq,nested d.isLt] at child
    have left : Begins (d.val+1) A := by
      rintro z rest rfl
      exact earlier _ List.mem_cons_self (first z _ rfl)
    have active := (legalPath_append ..).mp legal
    have blocks := ih (show d.val+1 ≤ n by omega) active.1
      (fun d' lt => home d' (by omega)) left child low up
    rw [← equal_high d.isLt c earlier] at blocks
    have fixed : ¬ Visits B (Fin.castLE hu d) := by
      rw [← trim_visits hu B d,tailEq]
      exact cut.idle
    have last := locked (r := u) (Fin.castLE hu d) (Nat.le_of_lt d.isLt) _ _ active.2.2 fixed
    have still : place (run c A) (Fin.castLE hu d) Y (Fin.castLE hu d) = Y := by simp [place]
    rw [still] at last
    rw [high_append,high,ite_eq_left dSmall]
    apply (blocks.append (.one last cut.source)).weaken
    have sum : start (i+1) (s+1) = start (i+1) s + start i (s+1) := by rw [start]
    unfold allowance
    rw [Nat.succ_eq_add_one s]
    split <;> split <;> omega

end Tower

/-- End immediately after a move of the low group, or at the empty
prefix. No final suffix consisting only of higher actions is included. -/
def Ends (u : Nat) (xs : List (Move n p)) : Prop :=
  ∀ pre z, xs = pre ++ [z] → z.1.val < u

private theorem starts_reverse {A B : List (Move n p)}
    (c : Board n p) (stop : Ends u (A ++ B)) : Begins u (retrace c B) := by
  intro z rest eq
  by_cases empty : B = []
  · simp [empty,retrace] at eq
  obtain ⟨W,split⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast empty)
  have small := stop (A ++ W) (B.getLast empty) (by rw [List.append_assoc,← split])
  rw [split,retrace_append] at eq
  simp only [retrace,List.nil_append,List.singleton_append] at eq
  rw [← (List.cons.inj eq).1]
  exact small

private theorem retrace_high (u : Nat) {c : Board n p} (leg : LegalPath c xs) :
    high u (run c xs) (retrace c xs) = (high u c xs).reverse := by
  induction xs generalizing c with
  | nil => rfl
  | cons z xs ih =>
    have now := (retrace_path leg.2).2.1
    rw [retrace,run,high_append,ih leg.2,now]
    by_cases low : z.1.val < u
    · simp [high,low]
    · simp [high,low,place,edge_symm (c z.1) z.2]

private theorem retrace_trim {c : Board n p} {b : Board u p}
    (hu : u ≤ n) (same : ∀ i, b i = c (Fin.castLE hu i)) (xs : List (Move n p)) :
    trim u (retrace c xs) = retrace b (trim u xs) := by
  induction xs generalizing c b with
  | nil => rfl
  | cons z xs ih =>
    rw [retrace,trim_append]
    by_cases small : z.1.val < u
    · let f : Fin u := ⟨z.1.val,small⟩
      have next : ∀ i, place b f z.2 i = place c z.1 z.2 (Fin.castLE hu i) := by
        intro i
        have iff : Fin.castLE hu i = z.1 ↔ i = f := by simp [Fin.ext_iff,f]
        simp [place,same,iff]
      have initial : b f = c z.1 := same f
      rw [ih next,trim_keep (a := (z.1,c z.1)) small,trim_keep small,retrace]
      change _ = _ ++ [(f,b f)]
      rw [initial]
      rfl
    · have next : ∀ i, b i = place c z.1 z.2 (Fin.castLE hu i) := by
        intro i
        have ne : Fin.castLE hu i ≠ z.1 := fun e => small (by rw [← e]; exact i.isLt)
        simp only [place,ne,ite_false,same]
      rw [ih next,trim_drop (a := (z.1,c z.1)) small,trim_drop small]
      simp [trim]

private theorem before {P : Fin p} (legal : LegalPath (fun _ => P) xs)
    {a : Fin n} (fixed : ¬ Visits xs a) (rank : a.val+1 = u) :
    high u (fun _ => P) xs = [] := by
  apply high_idle
  intro d ge hit
  obtain ⟨A,V,B,rfl,clean⟩ := first_disk_move d xs hit
  obtain ⟨first,rest⟩ := (legalPath_append ..).mp legal
  have low : a < d := by omega
  have st := rest.1.2 a low
  exact st.1 ((run_stationary _ a A (fun z hz e => fixed
    ⟨z,List.mem_append_left _ hz,e⟩)).trans (run_stationary (fun _ => P) d A clean).symm)

section Forward

variable {P Y X : Fin (i+4)} {zs : List (Move n (i+4))}

/-- A complete optimal low transfer, interleaved with any legal
higher actions and cut just after its last low move. The conclusion
uses the original order of higher actions. -/
theorem forward (level : 2 ≤ t) (hu : u ≤ n)
    (lo : start (i+1) t ≤ u) (hi : u ≤ start (i+1) (t+1))
    (ne : P ≠ Y) (leg : LegalPath (fun _ => P) zs) (stop : Ends u zs)
    (home : ∀ d : Fin n, d.val < u → run (fun _ => P) zs d = Y)
    (price : (trim u zs).length = distance (i+1) u) :
    Sparse Y (allowance (i+1) t u) (high u (fun _ => P) zs) := by
  have enough := Global.enough level lo
  let d : Fin u := ⟨u-1,by omega⟩
  have last : d.val+1 = u := by simp only [d]; omega
  obtain ⟨valid,board,_⟩ := Metric.project (b := fun _ => P) hu (fun _ => rfl) leg
  have finish : run (fun _ => P) (trim u zs) = fun _ => Y := by
    funext a
    exact (board a).trans (home _ a.isLt)
  rw [frameStewart_distance] at price
  obtain ⟨left,back,first,second,agree,eq⟩ := decompose last ne valid finish price
  obtain ⟨A,B,split,pre,post⟩ := splitTrim hu eq
  rw [split] at leg stop home ⊢
  obtain ⟨front,step,legal⟩ := (legalPath_append ..).mp leg
  have fixed : ¬ Visits A (Fin.castLE hu d) := by
    rw [← trim_visits hu A d,pre]
    exact first.idle
  have silent := before front fixed (u := u) last
  let C := place (run (fun _ => P) A) (Fin.castLE hu d) Y
  have initial (a : Fin u) : run (fun _ => Y) back a = C (Fin.castLE hu a) := by
    by_cases ad : a = d
    · subst a
      simp [C,place,second.source]
    have prev := (Metric.project (b := fun _ => P) hu (fun _ => rfl) front).2.1 a
    rw [pre] at prev
    have ne : Fin.castLE hu a ≠ Fin.castLE hu d := fun e =>
      ad (Fin.ext (congrArg (@Fin.val n) e))
    rw [← agree a (by omega),prev]
    simp [C,place,ne]
  have reversed : trim u (retrace C B) = back := by
    rw [retrace_trim hu initial,post]
    exact (retrace_path ((legalPath_append ..).mp second.legal).1).2.2
  have legB : LegalPath C B := legal
  have parked (e : Fin n) (he : e.val < u) : run C B e = Y := by
    have h := home e he
    rw [run_append,run] at h
    exact h
  have begins := starts_reverse (A := A ++ [(Fin.castLE hu d,Y)]) (B := B) C
    (by simpa only [List.append_assoc,List.singleton_append] using stop)
  have bound := compressed level hu (retrace_path legB).1 parked begins
    (m := d) (X := P) (by rw [reversed]; exact second) lo hi
  rw [retrace_high _ legB] at bound
  rw [high_append,silent,List.nil_append,high,ite_eq_left
    (show (Fin.castLE hu d,Y).1.val < u from d.isLt)]
  simpa only [List.reverse_reverse] using bound.reverse

private theorem split_end (u : Nat) (xs : List (Move n p)) :
    ∃ A B, xs = A ++ B ∧ Ends u A ∧ ∀ z ∈ B, u ≤ z.1.val := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp [Ends],by simp⟩
  | cons z xs ih =>
    obtain ⟨A,B,rfl,stop,quiet⟩ := ih
    cases A with
    | nil =>
      by_cases low : z.1.val < u
      · refine ⟨[z],B,rfl,?_,quiet⟩
        intro pre w eq
        have len := congrArg List.length eq
        have empty : pre = [] := by simpa using len.symm
        subst pre
        exact (List.cons.inj eq).1 ▸ low
      · exact ⟨[],z::B,rfl,by simp [Ends],List.forall_mem_cons.mpr ⟨by omega,quiet⟩⟩
    | cons b bs =>
      refine ⟨z::b::bs,B,rfl,?_,quiet⟩
      intro pre w eq
      cases pre with
      | nil => simp at eq
      | cons y ys => exact stop ys w (List.cons.inj eq).2

private theorem unfinished {A B : List (Move n (i+4))}
    (hu : u ≤ n) (ne : P ≠ Y) (leg : LegalPath (fun _ => P) (A ++ B))
    (price : (trim u (A ++ B)).length = distance (i+1) u)
    (later : ∃ z ∈ B, z.1.val < u) :
    ∃ d : Fin n, d.val < u ∧ run (fun _ => P) A d ≠ Y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨valid,board,_⟩ := Metric.project (b := fun _ => P) hu (fun _ => rfl)
    ((legalPath_append ..).mp leg).1
  have atY : run (fun _ => P) (trim u A) = fun _ => Y := by
    funext d
    rw [board]
    apply Classical.byContradiction
    exact fun e => no ⟨_,d.isLt,e⟩
  have low := tower_lower (i+1) u P Y ne _ valid atY
  obtain ⟨z,hz,lt⟩ := later
  have pos : 0 < (trim u B).length := List.length_pos_of_mem
    (show (⟨z.1.val,lt⟩,z.2) ∈ trim u B from List.mem_filterMap.mpr ⟨z,hz,by simp [lt]⟩)
  rw [trim_append,List.length_append] at price
  omega

open Budget Arranged Endpoints

/-- Necessary block bound for the entire portion of high traffic
strictly before the first tower settles. The witness identifies the
first group and the physical cut. No earlier cut with a low move still
to come can already have the first tower at its target. -/
theorem necessary {m : Fin n} (level : 3 ≤ t)
    (lo : start (i+1) t ≤ n) (hi : n ≤ start (i+1) (t+1))
    (h : MetricHalf (i+1) P X m zs) :
    ∃ a cs A B, Arranged.Ordered (a::cs) n (t-2) (run (fun _ => P) zs) ∧
      Exact (a::cs) P X (run (fun _ => P) zs) ∧
      zs = A ++ B ∧ Ends a.disks.length A ∧ (∀ z ∈ B, a.disks.length ≤ z.1.val) ∧
      (∀ d : Fin n, d.val < a.disks.length → run (fun _ => P) A d = a.peg) ∧
      (∀ L R, zs = L ++ R → (∃ z ∈ R, z.1.val < a.disks.length) →
        ∃ d : Fin n, d.val < a.disks.length ∧ run (fun _ => P) L d ≠ a.peg) ∧
      Sparse a.peg (allowance (i+1) (t-1) a.disks.length)
        (high a.disks.length (fun _ => P) A) := by
  obtain ⟨cols,ord,ex,time⟩ := Timing.half level lo hi h
  have indices : cols.map Column.index = (List.range ((i+1)+1)).reverse := ord.indices
  rw [List.range_succ,List.reverse_append,List.reverse_singleton] at indices
  cases cols with
  | nil => simp at indices
  | cons a cs =>
    have idx : a.index = i+1 := (List.cons.inj indices).1
    let u := a.disks.length
    have range (d : Fin n) : d ∈ a.disks ↔ d.val < u := by
      simpa [listed,u] using ex.interval [] a cs rfl d
    obtain ⟨tip,_,home,low,up⟩ := ord.columns a List.mem_cons_self
    rw [idx,show t-2+1 = t-1 by omega] at low
    rw [idx,show t-2+2 = t-1+1 by omega] at up
    have fits : u ≤ n := by
      have count := congrArg List.length (Endpoints.ranks ord)
      simp only [List.length_map,List.length_range,listed,List.flatMap_cons,
        List.length_append] at count
      dsimp [u]
      omega
    have ne := ((ex.pegs a.peg).mp (List.mem_map_of_mem List.mem_cons_self)).1.symm
    have legal := ((legalPath_append ..).mp h.legal).1
    have price : (trim u zs).length = distance (i+1) u := by
      have eq : Coverage.outer u zs = track a zs := by
        apply List.filter_congr
        intro z _
        simp only [range]
      rw [trim_length,eq]
      have fee := (time.groups a List.mem_cons_self).price
      rw [idx] at fee
      exact fee
    obtain ⟨A,B,eq,stop,quiet⟩ := split_end u zs
    have parked (d : Fin n) (lt : d.val < u) : run (fun _ => P) A d = a.peg := by
      have there := home d ((range d).mpr lt)
      rw [eq,run_append,run_stationary _ d B (fun z hz e => by
        have := quiet z hz; rw [e] at this; omega)] at there
      exact there
    refine ⟨a,cs,A,B,ord,ex,eq,stop,quiet,parked,?_,?_⟩
    · intro L R split later
      rw [split] at legal price
      exact unfinished fits ne legal price later
    · rw [eq] at legal price
      have silence : (trim u B).length = 0 := by
        rw [trim_length]
        have empty : Coverage.outer u B = [] := List.filter_eq_nil_iff.mpr
          (fun z hz e => (Nat.not_lt.mpr (quiet z hz)) (of_decide_eq_true e))
        rw [empty]
        rfl
      rw [trim_append,List.length_append,silence,Nat.add_zero] at price
      exact forward (by omega) fits low up ne ((legalPath_append ..).mp legal).1 stop parked price

end Forward

end Hanoi.Replay.Early
