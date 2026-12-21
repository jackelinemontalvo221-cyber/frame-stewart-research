module

public import ShortCore

@[expose] public section

/-!
# Constructing a short transfer from its midpoint, in reverse

Once ranks ≥ k are on S, all smaller disks whose bottom has already
returned to S wait on separate pegs. To return the next bottom, take
its blockers from the top one by one and use any empty peg. The
criterion supplies a free peg for each of these moves.
-/

namespace Hanoi.Replay.Short
open Essential Propagation Metric

set_option autoImplicit false

variable {n p i k : Nat} {S T : Fin p} {c b : Board n p} {m d x : Fin n}
  {f : Fin n → Fin n}

private def Alone (b : Board n p) (x : Fin n) : Prop :=
  ∀ y, y ≠ x → b y ≠ b x

private def Block (b : Board n p) (d x : Fin n) : Prop := x < d ∧ b x = b d

private structure Aligned (f : Fin n → Fin n) (c : Board n p) (S : Fin p)
    (k : Nat) (b : Board n p) : Prop where
  source : ∀ x, b x = S ↔ k ≤ x.val
  same : ∀ x, (f x).val < k → b x = c x
  alone : ∀ x, x.val < k → k ≤ (f x).val → Alone b x

private structure Clearing (f : Fin n → Fin n) (c : Board n p) (S : Fin p)
    (d : Fin n) (b : Board n p) : Prop where
  source : ∀ x, b x = S ↔ d < x
  same : ∀ x, f x < d → b x = c x
  away : ∀ x, x < d → d ≤ f x → Alone b x ∨ Block b d x
  on : ∀ x, Block b d x → f x = d

private theorem Aligned.start (floor : IsBottom c f) (h : Aligned f c S (d.val+1) b) :
    Clearing f c S d b := by
  refine ⟨h.source,fun x hx => h.same x (by omega),?_,?_⟩
  · intro x lt bound
    by_cases eq : f x = d
    · have direct := floor.fixed x
      rw [eq] at direct
      refine .inr ⟨lt,?_⟩
      rw [h.same x (by omega),h.same d (by omega),←floor.same x,eq]
    · exact .inl (h.alone x (by omega) (by omega))
  · rintro x ⟨lt,eq⟩
    have small : (f x).val < d.val+1 := by
      apply Classical.byContradiction
      intro bad
      exact h.alone x (by omega) (by omega) d (by omega) eq.symm
    have fixed : f d = d := by
      apply Classical.byContradiction
      intro bad
      have le := floor.le d
      exact h.alone d (by omega) (by omega) x (by omega) eq
    rw [h.same x small,h.same d (by omega)] at eq
    exact floor.inj (floor.fixed x) fixed ((floor.same x).trans eq)

/-- The blocking disk x is already on d. Omit x when listing occupied
pegs. Each other peg is S, the peg of d, or the peg of a waiting rank. -/
private theorem emptyPeg (floor : IsBottom c f) (h : Clearing f c S d b)
    (block : Block b d x) (space : count (Waiting f d) + 2 ≤ p) :
    ∃ Y, Y ≠ S ∧ ∀ z, b z ≠ Y := by
  let keys := ranks (fun z => Waiting f d z ∧ z ≠ x)
  let used := S :: b d :: keys.map b
  have earlier : x ∈ ranks (Waiting f d) := mem_ranks.mpr
    ⟨block.1,.inr (by rw [h.on x block]; exact Fin.le_refl _)⟩
  have len : used.length < p := by
    have cut := count_remove (mem_ranks.mp earlier)
    change keys.length + 1 = _ at cut
    simp only [used,List.length_cons,List.length_map]
    omega
  have covers (z : Fin n) : b z ∈ used := by
    by_cases gt : d < z
    · rw [(h.source z).mpr gt]
      exact List.mem_cons_self
    by_cases eq : b z = b d
    · rw [eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have lt : z < d := by
      have : z ≠ d := fun e => eq (congrArg _ e)
      omega
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    by_cases before : f z < d
    · have nz : f z ≠ x := fun e => by
        have := floor.fixed z
        rw [e,h.on x block] at this
        have := block.1
        omega
      refine ⟨f z,mem_ranks.mpr ⟨⟨before,.inl (floor.fixed z)⟩,nz⟩,?_⟩
      rw [h.same _ (by rw [floor.fixed]; exact before),h.same _ before,floor.same]
    · refine ⟨z,mem_ranks.mpr ⟨⟨lt,.inr (by omega)⟩,?_⟩,rfl⟩
      exact fun e => eq ((congrArg b e).trans block.2)
  have free : ∃ Y : Fin p, Y ∉ used := by
    apply Classical.byContradiction
    intro fail
    have sub : List.finRange p ⊆ used :=
      fun {Y} _ => Classical.byContradiction (fun off => fail ⟨Y,off⟩)
    have bad := (List.nodup_finRange p).length_le_of_subset sub
    rw [List.length_finRange] at bad
    omega
  obtain ⟨Y,off⟩ := free
  exact ⟨Y,fun eq => off (eq.symm ▸ List.mem_cons_self),fun z eq => off (eq ▸ covers z)⟩


private theorem Clearing.remove {Y : Fin p} (h : Clearing f c S d b)
    (block : Block b d x) (ne : Y ≠ S) (off : ∀ z, b z ≠ Y) :
    Clearing f c S d (place b x Y) ∧
    count (Block (place b x Y) d) + 1 = count (Block b d) := by
  have lt := block.1
  have dx : d ≠ x := by omega
  have changed (z : Fin n) :
      Block (place b x Y) d z ↔ Block b d z ∧ z ≠ x := by
    by_cases eq : z = x
    · subst z
      simp [Block,place,dx,(off d).symm]
    · simp [Block,place,dx,eq]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro z
    by_cases eq : z = x
    · subst z; simp [place,ne]; omega
    · simpa only [place,ite_eq_right eq] using h.source z
  · intro z before
    have zx : z ≠ x := by
      rintro rfl
      rw [h.on _ block] at before
      omega
    simp [place,zx,h.same _ before]
  · intro z hz late
    by_cases eq : z = x
    · subst z
      exact .inl (fun w diff => by simp [place,diff,off])
    rcases h.away z hz late with alone | old
    · left
      intro w diff
      by_cases wx : w = x
      · subst w; simp [place,eq,(off z).symm]
      · simpa only [place,ite_eq_right eq,ite_eq_right wx] using alone _ diff
    · exact .inr ((changed _).mpr ⟨old,eq⟩)
  · intro z hz
    exact h.on z ((changed z).mp hz).1
  · rw [count_congr changed]
    exact count_remove block

private theorem clear (floor : IsBottom c f) (h : Clearing f c S d b)
    (room : f d = d → count (Waiting f d)+2 ≤ p) :
    ∃ ms, LegalPath b ms ∧ Clearing f c S d (run b ms) ∧
      (∀ x, ¬ Block (run b ms) d x) ∧ ms.length = count (Block b d) ∧
      ∀ a ∈ ms, a.1 < d := by
  suffices aux : ∀ k, count (Block b d) ≤ k →
      ∃ ms, LegalPath b ms ∧ Clearing f c S d (run b ms) ∧
        (∀ x, ¬ Block (run b ms) d x) ∧ ms.length = count (Block b d) ∧
        ∀ a ∈ ms, a.1 < d from aux _ (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    intro bound
    by_cases empty : ∀ x, ¬ Block b d x
    · exact ⟨[],trivial,h,empty,(count_zero empty).symm,by simp⟩
    have existsX : ∃ x, Block b d x := by
      exact Classical.byContradiction (fun no => empty (fun x hx => no ⟨x,hx⟩))
    obtain ⟨a,ha⟩ := existsX
    let xs := ranks (Block b d)
    have some : xs ≠ [] := List.ne_nil_of_mem (a := a) (mem_ranks.mpr ha)
    let x := xs.min some
    have block : Block b d x := (mem_ranks (A := Block b d)).mp (List.min_mem some)
    have fixed : f d = d := by
      have := floor.fixed x
      rw [h.on x block] at this
      exact this
    obtain ⟨Y,ne,off⟩ := emptyPeg floor h block (room fixed)
    have leg : Legal b (x,Y) := by
      refine ⟨off x,fun z lt => ⟨?_,off z⟩⟩
      intro eq
      have zmem : z ∈ xs := mem_ranks.mpr ⟨Fin.lt_trans lt block.1,eq.trans block.2⟩
      have le : x ≤ z := List.min_le_of_mem zmem
      change z < x at lt
      omega
    obtain ⟨next,cost⟩ := h.remove block ne off
    obtain ⟨ms,path,done,stop,len,small⟩ := ih (count (Block (place b x Y) d))
      (by omega) next (Nat.le_refl _)
    refine ⟨(x,Y)::ms,⟨leg,path⟩,done,stop,by rw [List.length_cons,len,cost],?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact block.1
    · exact small _ hu


/-- The budget for all temporary moves associated with bottom ranks
strictly below k. -/
private noncomputable def extra (f : Fin n → Fin n) (k : Nat) :=
  count (fun x => f x ≠ x ∧ (f x).val < k)

private theorem feeStep (floor : IsBottom c f) (h : Aligned f c S (d.val+1) b) :
    extra f (d.val+1) = extra f d.val + count (Block b d) := by
  unfold extra
  refine count_union_disjoint (fun x => ?_) ?_
  · have eq : Block b d x ↔ x < d ∧ f x = d := by
      refine ⟨fun hx => ⟨hx.1,(h.start floor).on _ hx⟩,?_⟩
      rintro ⟨lt,same⟩
      have fixed := floor.fixed x
      rw [same] at fixed
      exact ⟨lt,by rw [h.same x (by omega),h.same d (by omega),← floor.same x,same]⟩
    rw [eq]
    have := floor.le x
    omega
  · intro x hx block
    have := (h.start floor).on _ block
    omega

private theorem goHome (floor : IsBottom c f) (h : Clearing f c S d b)
    (stop : ∀ x, ¬ Block b d x) :
    Legal b (d,S) ∧ Aligned f c S d.val (place b d S) := by
  have free (x : Fin n) (hx : x < d) : b x ≠ S := fun e => by
    have := (h.source x).mp e
    omega
  refine ⟨⟨fun eq => by have := (h.source d).mp eq; omega,?_⟩,⟨?_,?_,?_⟩⟩
  · intro x hx
    exact ⟨fun e => stop x ⟨hx,e⟩,free x hx⟩
  · intro x
    by_cases eq : x = d
    · subst x; simp [place]
    · rw [place,ite_eq_right eq,h.source]
      omega
  · intro x lt
    have lower := floor.le x
    rw [place,ite_eq_right (show x ≠ d by omega)]
    exact h.same x lt
  · intro x hx late
    have alone := (h.away x hx late).resolve_right (stop x)
    intro y ne
    by_cases eq : y = d
    · subst y; simp [place,show x ≠ d by omega,(free x hx).symm]
    · simpa only [place,ite_eq_right eq,ite_eq_right (show x ≠ d by omega)] using alone y ne

private theorem sweep (floor : IsBottom c f) (h : Aligned f c S k b) (bound : k ≤ m.val)
    (room : ∀ d, d < m → f d = d → count (Waiting f d)+2 ≤ p) :
    ∃ ms, LegalPath b ms ∧ run b ms = (fun _ => S) ∧ ms.length = k + extra f k ∧
      ∀ a ∈ ms, a.1.val < k := by
  induction k generalizing b with
  | zero =>
    refine ⟨[],trivial,funext (fun x => (h.source x).mpr (Nat.zero_le _)),?_,by simp⟩
    rw [extra,count_zero (by intro x h; omega)]
    rfl
  | succ k ih =>
    let d : Fin n := ⟨k,by omega⟩
    have lt : d < m := bound
    obtain ⟨xs,path,state,free,len,low⟩ := clear floor (h.start (d := d) floor) (room d lt)
    obtain ⟨step,next⟩ := goHome floor state free
    obtain ⟨ys,legal,done,size,small⟩ := ih next (by omega)
    refine ⟨xs ++ (d,S)::ys, (legalPath_append ..).mpr ⟨path,step,legal⟩,
      by rw [run_append]; exact done, ?_, ?_⟩
    · have eq := feeStep (d := d) floor h
      simp only [d] at eq len
      rw [List.length_append,List.length_cons,len,size]
      omega
    · intro a ha
      rcases List.mem_append.mp ha with old | more
      · have le : a.1.val < k := low a old
        omega
      · rcases List.mem_cons.mp more with rfl | later
        · exact Nat.lt_succ_self k
        · have := small a later
          omega

theorem backward (last : m.val+1=n) (h : Criterion S T m c) :
    ∃ ms, LegalPath c ms ∧ run c ms = (fun _ => S) ∧
      ms.length + 1 + min n (p-1) = 2*n ∧ ¬ Visits ms m := by
  have floor := bottom_spec c
  have initial : Aligned (bottom c) c S m.val c := by
    refine ⟨?_,fun _ _ => rfl,?_⟩
    · intro x
      by_cases eq : x = m
      · subst x; simp [h.source]
      · have off := (h.clear x (by omega)).1
        exact iff_of_false off (by omega)
    · intro x hx late
      have := h.toReady.below last floor (x := x) hx
      omega
  obtain ⟨ms,legal,done,len,small⟩ := sweep floor initial (Nat.le_refl _) h.room
  have extraCount : extra (bottom c) m.val = count (fun x => ¬ bottom c x = x) := by
    apply count_congr
    intro x
    refine ⟨fun v => v.1,fun ne => ⟨ne,?_⟩⟩
    have le := floor.le x
    exact h.toReady.below last floor (by omega)
  have total := count_compl (fun x => bottom c x = x)
  rw [h.used,←extraCount] at total
  refine ⟨ms,legal,done,by omega,?_⟩
  rintro ⟨a,ha,eq⟩
  have := small a ha
  omega

end Hanoi.Replay.Short
