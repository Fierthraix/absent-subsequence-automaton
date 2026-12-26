/-!
# An inverse algorithm for counts of absent subsequences

Adamson et al. (arXiv:2407.18599v2, p. 29), arbitrary finite nonempty
alphabet and arbitrary query length k above the universality index i.
The internal parameter g is k-i-1. A target count is denoted by d.

* correct proves recognition by a bounded table updated right to left.
* capacity_eq, faithful, contained certify an explicit bound on state count.
* count_eq and solutions_distinct justify the fixed-length counting recurrence.
* inverse tests existence for unrestricted source lengths.
* stable_tail gives a cutoff for length feasibility.
* finite_total and infinite_total distinguish finite counts from infinity.
* relative and parameter_reduction remove a dependency on the index in
  the table space and reduce the large-alphabet question constructively.

Words are ordinary lists. A complete duplicate-free enumeration of candidates
is filtered by List.Sublist. The only library is the implicit Lean Init.
The tabulation, graph exploration and complexity analysis in the note are
separate from the proofs of the recurrences here.
-/
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

/-! ## Words and omissions over any finite nonempty alphabet -/

namespace Window
open List

/-- A finite alphabet presented without repetitions, with a distinguished letter
to exclude the empty alphabet. -/
structure Alphabet (α : Type) where
  letters : List α
  distinct : letters.Nodup
  complete : ∀ x : α, x ∈ letters
  first : α

variable {α : Type}

/-- Summation by a supplied list, with no implicit multiplicity convention. -/
def total (l : List α) (f : α → Nat) : Nat :=
  (l.map f).sum

theorem total_cons (x : α) (l : List α) (f : α → Nat) :
    total (x::l) f = f x + total l f := rfl

theorem total_eq {l : List α} {f g : α → Nat} (h : ∀ x, f x = g x) :
    total l f = total l g := by rw [funext h]

theorem total_zero {l : List α} {f : α → Nat} :
    total l f = 0 ↔ ∀ x ∈ l, f x=0 := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp [total_cons,ih]

theorem total_lower {l : List α} {f : α → Nat} {x : α} (h : x ∈ l) :
    f x ≤ total l f := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [total_cons]
    rcases mem_cons.mp h with rfl|h
    · omega
    have := ih h
    omega

def withHeads (l : List α) (u : List (List α)) : List (List α) :=
  l.flatMap (fun x => u.map (List.cons x))

theorem heads_cons (x : α) (l : List α) (u : List (List α)) :
    withHeads (x::l) u = u.map (List.cons x) ++ withHeads l u := rfl

theorem head_distinct (x : α) {l : List (List α)} (h : l.Nodup) :
    (l.map (List.cons x)).Nodup := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := nodup_cons.mp h
    simpa [hv] using ih hl

theorem heads_distinct {l : List α} {u : List (List α)} (hl : l.Nodup) (hu : u.Nodup) :
    (withHeads l u).Nodup := by
  induction l with
  | nil => simp [withHeads]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := nodup_cons.mp hl
    rw [heads_cons,nodup_append]
    refine ⟨head_distinct x hu,ih hl,?_⟩
    intro a ha b hb
    obtain ⟨v,_,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,hy'⟩ := mem_flatMap.mp hb
    obtain ⟨z,_,rfl⟩ := mem_map.mp hy'
    intro e
    have := (List.cons.inj e).1
    exact hx (this.symm ▸ hy)

theorem heads_length (l : List α) (u : List (List α)) :
    (withHeads l u).length = l.length*u.length := by
  induction l with
  | nil => simp [withHeads]
  | cons x l ih => rw [heads_cons,length_append,length_map,ih,length_cons,Nat.succ_mul,Nat.add_comm]

variable (A : Alphabet α)

def words : Nat → List (List α)
  | 0 => [[]]
  | n+1 => withHeads A.letters (words n)

theorem words_distinct (n : Nat) : (words A n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih => exact heads_distinct A.distinct ih

theorem words_count (n : Nat) : (words A n).length = A.letters.length^n := by
  induction n with
  | zero => simp [words]
  | succ n ih => rw [words,heads_length,ih,Nat.pow_succ,Nat.mul_comm]

@[simp] theorem mem_words (v : List α) (n : Nat) : v ∈ words A n ↔ v.length=n := by
  induction n generalizing v with
  | zero => simp [words]
  | succ n ih =>
    cases v with
    | nil => simp [words,withHeads]
    | cons x v => simp [words,withHeads,ih,A.complete]

theorem filter_heads (l : List α) (u : List (List α)) (P : List α → Bool) :
    ((withHeads l u).filter P).length =
      total l (fun x => (u.filter (fun v => P (x::v))).length) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [heads_cons,filter_append,length_append,filter_map,length_map,ih,total_cons]
    rfl

variable [DecidableEq α]

def absent (w v : List α) := decide (¬ v <+ w)

def missing (w : List α) (n : Nat) : Nat :=
  ((words A n).filter (absent w)).length

def row (w : List α) (n : Nat) (x : α) : Nat :=
  ((words A n).filter (fun v => absent w (x::v))).length

theorem missing_succ (w : List α) (n : Nat) :
    missing A w (n+1) = total A.letters (row A w n) :=
  filter_heads _ _ _

theorem missing_zero (w : List α) : missing A w 0 = 0 := by
  simp [missing,words,absent]

theorem universal (w : List α) (n : Nat) :
    missing A w n = 0 ↔ ∀ v : List α, v.length=n → v <+ w := by
  simp [missing,filter_eq_nil_iff,absent]

omit [DecidableEq α] in
theorem all_zero (f : α → Nat) :
    total A.letters f = 0 ↔ ∀ x, f x = 0 := by
  rw [total_zero]
  exact ⟨fun h x => h x (A.complete x),fun h x _ => h x⟩

theorem empty_row (x : α) (n : Nat) :
    row A [] n x = A.letters.length^n := by
  unfold row
  rw [filter_eq_self.mpr (by intro v _; simp [absent]),words_count]

omit [DecidableEq α] in
theorem keep {x y : α} {u v : List α} (h : x ≠ y) :
    x :: u <+ y :: v ↔ x :: u <+ v := by
  rw [sublist_cons_iff]
  simp [h]

theorem update_row (y : α) (w : List α) (n : Nat) (x : α) :
    row A (y::w) n x = if x=y then missing A w n else row A w n x := by
  by_cases h : x=y
  · subst x; unfold row missing absent; simp only [cons_sublist_cons,if_true]
  · simp [row,absent,h,keep h]

theorem filter_le {β : Type} (l : List β) (f g : β → Bool)
    (h : ∀ x, f x → g x) : (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := h x
    rw [filter_cons,filter_cons]
    split <;> split <;> simp_all <;> omega

theorem row_lower (w : List α) (n : Nat) (x : α) :
    missing A w n ≤ row A w n x := by
  apply filter_le
  intro v
  simp only [absent,decide_eq_true_eq]
  exact fun h e => h (((List.Sublist.refl v).cons x).trans e)

theorem mono_step (w : List α) (n : Nat) :
    missing A w n ≤ missing A w (n+1) := by
  rw [missing_succ]
  exact Nat.le_trans (row_lower A w n A.first) (total_lower (A.complete _))

theorem mono (w : List α) {m n : Nat} (h : m ≤ n) :
    missing A w m ≤ missing A w n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (mono_step A w _)

def Exact (w : List α) (i : Nat) : Prop :=
  missing A w i = 0 ∧ 0 < missing A w (i+1)

theorem unique {w : List α} {i j : Nat} (h : Exact A w i) (e : Exact A w j) : i=j := by
  unfold Exact at *
  by_cases h1 : i < j
  · have := mono A w (show i+1 ≤ j by omega);omega
  by_cases h2 : j < i
  · have := mono A w (show j+1 ≤ i by omega);omega
  omega

end Window

/-! ## One-step index changes and exact clipping -/

namespace Window
open List
variable {α : Type} (A : Alphabet α) [DecidableEq α]

theorem exact_empty : Exact A [] 0 := by
  refine ⟨missing_zero _ _,?_⟩
  rw [missing_succ]
  have h := total_lower (f:=row A [] 0) (A.complete A.first)
  rw [empty_row,Nat.pow_zero] at h
  omega

theorem stays {w : List α} {i : Nat} (h : Exact A w i) (x : α) :
    missing A (x::w) i = 0 := by
  apply (universal _ _ _).mpr
  intro v hv
  exact ((universal _ _ _).mp h.1 v hv).cons x

/-- Every coordinate one level above the current first missing length
stays positive when we prepend one letter. -/
theorem refreshed {w : List α} {i : Nat} (h : Exact A w i) (y x : α) :
    0 < row A (y::w) (i+1) x := by
  rw [update_row]
  split
  · exact h.2
  · exact Nat.lt_of_lt_of_le h.2 (row_lower _ _ _ _)

theorem increase {w : List α} {i : Nat} (h : Exact A w i) (y : α)
    (e : missing A (y::w) (i+1) = 0) : Exact A (y::w) (i+1) := by
  refine ⟨e,?_⟩
  rw [missing_succ]
  exact Nat.lt_of_lt_of_le (refreshed A h y A.first) (total_lower (A.complete _))

end Window

namespace Window
variable {α : Type}

/-- Clipping at d+1 keeps the distinctions between below, equal and above d. -/
abbrev Digit (d : Nat) := Fin (d+2)
def clip (d x : Nat) := min x (d+1)
def encode (d x : Nat) : Digit d := ⟨clip d x,by unfold clip;omega⟩

theorem clipped_add (d x y : Nat) :
    clip d (clip d x + clip d y) = clip d (x+y) := by unfold clip;omega

theorem clipped_total (d : Nat) {l : List α} {f g : α → Nat}
    (h : ∀ x, f x = clip d (g x)) :
    clip d (total l f) = clip d (total l g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total_cons,total_cons,h]
    have hn : clip d (clip d (g x)) = clip d (g x) := by unfold clip;omega
    rw [← clipped_add d (clip d (g x)) (total l f),hn,ih,clipped_add]

theorem clipped_zero (d m : Nat) : clip d m=0 ↔ m=0 := by unfold clip;omega
theorem clipped_exact (d m : Nat) : clip d m=d ↔ m=d := by unfold clip;omega

end Window

/-! ## The moving table and recognition theorem -/

namespace Window

/-- The gap is g+1. Columns 0 through g are fully known, with one guard column. -/
abbrev Table (α : Type) (g d : Nat) := Fin (g+2) → α → Digit d
abbrev State (α : Type) (i g d : Nat) := Digit i × Table α g d

variable {α : Type} {i g d : Nat}

def get (B : Table α g d) (r : Nat) (x : α) : Nat :=
  if e : r < g+2 then (B ⟨r,e⟩ x).val else 0

def bound (g d : Nat) (f : Nat → α → Nat) : Table α g d :=
  fun r x => encode d (f r.val x)

theorem get_bound {r : Nat} (hr : r < g+2) (f : Nat → α → Nat) (x : α) :
    get (bound g d f) r x = clip d (f r x) := by
  rw [get,dif_pos hr];rfl

theorem get_le (B : Table α g d) (r : Nat) (x : α) : get B r x ≤ d+1 := by
  unfold get
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · omega

variable (A : Alphabet α)

/-- Values in the table before processing any letters. -/
def init (i g d : Nat) : State α i g d :=
  (encode i 0,bound g d (fun r _ => A.letters.length^r))

variable [DecidableEq α]

/-- The guard cell is required only in rows with zero in column zero. -/
def Tracks (w : List α) (j : Nat) (B : Table α g d) : Prop :=
  ∀ r, r < g+2 → ∀ x, (r ≤ g ∨ row A w j x=0) →
    get B r x = clip d (row A w (j+r) x)

def Good (w : List α) (j : Nat) (s : State α i g d) : Prop :=
  Exact A w j ∧ s.1.val = clip i j ∧ Tracks A w j s.2

theorem start_ok (i g d : Nat) : Good A [] 0 (init A i g d) := by
  refine ⟨exact_empty A,rfl,?_⟩
  intro r hr x _
  unfold init
  rw [get_bound hr,empty_row,Nat.zero_add]

/-- Overwrite the row for y before deciding whether the index increases. -/
def raw (B : Table α g d) (y : α) (r : Nat) (x : α) : Nat :=
  if x=y then
    if r=0 then 0 else total A.letters (get B (r-1))
  else get B r x

def write (B : Table α g d) (y : α) : Table α g d := bound g d (raw A B y)

theorem write_ok {w : List α} {j : Nat} {B : Table α g d}
    (h : Exact A w j) (b : Tracks A w j B) (y : α) :
    Tracks A (y::w) j (write A B y) := by
  intro r hr x hc
  rw [write,get_bound hr,raw,update_row]
  by_cases e : x=y
  · rw [if_pos e,if_pos e]
    cases r with
    | zero =>
      rw [if_pos rfl,Nat.add_zero,h.1]
    | succ r =>
      rw [if_neg (by omega : ¬r+1=0),Nat.succ_sub_one,
          ← Nat.add_assoc,missing_succ]
      apply clipped_total
      exact fun z => b r (by omega) z (.inl (by omega))
  · rw [if_neg e,if_neg e]
    rw [update_row,if_neg e] at hc
    rw [b r hr x hc]
    unfold clip
    omega

theorem sum_ok {w : List α} {j : Nat} {B : Table α g d}
    (b : Tracks A w j B) {r : Nat} (hr : r ≤ g) :
    clip d (total A.letters (get B r)) = clip d (missing A w (j+r+1)) := by
  rw [missing_succ]
  exact clipped_total d (fun x => b r (by omega) x (.inl hr))

theorem column_zero {w : List α} {j : Nat} {B : Table α g d}
    (b : Tracks A w j B) :
    total A.letters (get B 0) = 0 ↔ missing A w (j+1)=0 := by
  have s := sum_ok A b (Nat.zero_le _)
  rw [Nat.add_zero] at s
  rw [← clipped_zero d, s,clipped_zero]

/-- When column zero vanishes, the guard is valid in every row. -/
def shift (B : Table α g d) : Table α g d :=
  bound g d (fun r x => get B (r+1) x)

theorem shift_ok {w : List α} {j : Nat} (h : Exact A w j) (y : α)
    {B : Table α g d} (b : Tracks A (y::w) j B)
    (z : missing A (y::w) (j+1)=0) : Tracks A (y::w) (j+1) (shift B) := by
  intro r hr x hc
  have hpos := refreshed A h y x
  have h0 := ((all_zero A _).mp ((missing_succ _ _ _).symm.trans z)) x
  have ht : r ≤ g := by omega
  rw [shift,get_bound hr,b (r+1) (by omega) x (.inr h0),
      show j+(r+1)=j+1+r by omega]
  unfold clip
  omega

def step (y : α) (s : State α i g d) : State α i g d :=
  let B := write A s.2 y
  if total A.letters (get B 0) = 0 then
    (encode i (s.1.val+1),shift B)
  else (s.1,B)

theorem advance {w : List α} {j : Nat} {s : State α i g d}
    (h : Good A w j s) (y : α) : ∃ k, Good A (y::w) k (step A y s) := by
  obtain ⟨hw,hi,b⟩ := h
  have e := write_ok A hw b y
  unfold step
  dsimp only
  split
  · rename_i hz
    have h0 := (column_zero A e).mp hz
    refine ⟨j+1,increase A hw y h0,?_,shift_ok A hw y e h0⟩
    change clip i (s.1.val+1)=clip i (j+1)
    rw [hi]
    unfold clip;omega
  · rename_i hz
    have hp := mt (column_zero A e).mpr hz
    exact ⟨j,⟨stays A hw y,by omega⟩,hi,e⟩

def run (i g d : Nat) : List α → State α i g d
  | [] => init A i g d
  | y::w => step A y (run i g d w)

theorem run_ok (i g d : Nat) (w : List α) : ∃ j, Good A w j (run A i g d w) := by
  induction w with
  | nil => exact ⟨0,start_ok A i g d⟩
  | cons y w ih =>
    obtain ⟨j,h⟩ := ih
    exact advance A h y

def accept (s : State α i g d) : Bool :=
  decide (s.1.val=i ∧ clip d (total A.letters (get s.2 g)) = d)

/-- Membership in the inverse language. The query length is i+g+1. -/
def Target (i g d : Nat) (w : List α) : Prop :=
  Exact A w i ∧ missing A w (i+g+1) = d

theorem correct (i g d : Nat) (w : List α) :
    accept A (run A i g d w) = true ↔ Target A i g d w := by
  obtain ⟨j,h,hi,b⟩ := run_ok A i g d w
  rw [accept,decide_eq_true_eq,hi,clipped_exact,sum_ok A b (Nat.le_refl _),clipped_exact]
  constructor
  · rintro ⟨rfl,hm⟩
    exact ⟨h,hm⟩
  · rintro ⟨he,hm⟩
    have := unique A h he
    subst j
    exact ⟨rfl,hm⟩

end Window

/-! ## Encoding and bounding the states -/

namespace Window
open List

theorem fin_mem {n : Nat} (x : Fin n) : x ∈ finRange n := by
  have h : x.val < (finRange n).length := by simp
  have e := getElem_mem (l:=finRange n) h
  rw [getElem_finRange] at e
  exact e

def vectors (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | m+1 => withHeads (finRange n) (vectors n m)

theorem vectors_length (n m : Nat) : (vectors n m).length = n^m := by
  induction m with
  | zero => simp [vectors]
  | succ m ih => rw [vectors,heads_length,length_finRange,ih,Nat.pow_succ,Nat.mul_comm]

theorem vectors_mem {n : Nat} (v : List (Fin n)) (m : Nat) (h : v.length=m) :
    v ∈ vectors n m := by
  subst m
  induction v with
  | nil => simp [vectors]
  | cons x v ih =>
    rw [length_cons,vectors,withHeads,mem_flatMap]
    exact ⟨x,fin_mem x,mem_map.mpr ⟨v,ih,rfl⟩⟩

variable {α β : Type}

def pairs (l : List α) (u : List β) := l.flatMap (fun x => u.map (fun y => (x,y)))

theorem pairs_length (l : List α) (u : List β) :
    (pairs l u).length = l.length*u.length := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    change (u.map (fun y => (x,y)) ++ pairs l u).length = _
    rw [length_append,length_map,ih,length_cons,Nat.succ_mul,Nat.add_comm]

theorem pair_mem {l : List α} {u : List β} {x : α} {y : β} (hx : x ∈ l) (hy : y ∈ u) :
    (x,y) ∈ pairs l u :=
  mem_flatMap.mpr ⟨x,hx,mem_map.mpr ⟨y,hy,rfl⟩⟩

variable (A : Alphabet α) {i g d : Nat}

/-- A table is read in column order, followed within each column by letter order. -/
abbrev Code (i d : Nat) := Digit i × List (Digit d)

def code (s : State α i g d) : Code i d :=
  (s.1,(pairs (finRange (g+2)) A.letters).map (fun z => s.2 z.1 z.2))

def codes (i g d : Nat) : List (Code i d) :=
  pairs (finRange (i+2)) (vectors (d+2) ((g+2)*A.letters.length))

def capacity (i g d : Nat) := (i+2)*(d+2)^((g+2)*A.letters.length)

theorem capacity_eq (i g d : Nat) : (codes A i g d).length = capacity A i g d := by
  rw [codes,pairs_length,length_finRange,vectors_length,capacity]

theorem contained (s : State α i g d) : code A s ∈ codes A i g d := by
  apply pair_mem (fin_mem _)
  apply vectors_mem
  rw [length_map,pairs_length,length_finRange]

theorem faithful {s t : State α i g d} (h : code A s = code A t) : s=t := by
  have he := Prod.mk.inj h
  refine Prod.ext he.1 ?_
  funext r x
  exact (map_inj_left.mp he.2) (r,x) (pair_mem (fin_mem _) (A.complete _))

/-- A duplicate-free list drawn from a supply cannot be longer than it. -/
theorem sublength {l u : List β} (hn : l.Nodup) (h : ∀ x ∈ l, x ∈ u) :
    l.length ≤ u.length := by
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    obtain ⟨p,q,rfl⟩ := mem_iff_append.mp (h x (by simp))
    obtain ⟨hx,hl⟩ := nodup_cons.mp hn
    have b : ∀ y ∈ l, y ∈ p ++ q := by
      intro y hy
      have hy' := h y (mem_cons_of_mem _ hy)
      have hne : y ≠ x := by intro e;subst y;exact hx hy
      simpa [hne] using hy'
    have := ih hl b
    simp only [length_append,length_cons] at *
    omega

end Window

/-! ## A shortest path through the finite table space -/

namespace Window
open List
variable {α : Type} (A : Alphabet α) [DecidableEq α] {i g d : Nat}

/-- A trace contains the state at every suffix, including the empty suffix. -/
def trace (i g d : Nat) : List α → List (Code i d)
  | [] => [code A (init A i g d)]
  | x::v => code A (run A i g d (x::v)) :: trace i g d v

theorem trace_length (i g d : Nat) (w : List α) :
    (trace A i g d w).length=w.length+1 := by
  induction w with
  | nil => rfl
  | cons x v ih => rw [trace,length_cons,ih,length_cons]

theorem trace_member {w : List α} {c : Code i d} (h : c ∈ trace A i g d w) :
    ∃ v, v.length ≤ w.length ∧ code A (run A i g d v) = c := by
  induction w with
  | nil =>
    rw [trace,mem_singleton] at h
    exact ⟨[],Nat.le_refl _,h.symm⟩
  | cons x v ih =>
    rw [trace,mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_,Nat.le_refl _,rfl⟩
    · obtain ⟨u,hu,e⟩ := ih h
      exact ⟨u,by rw [length_cons];omega,e⟩

def Minimal (i g d : Nat) (w : List α) : Prop :=
  ∀ u : List α, run A i g d u = run A i g d w → w.length ≤ u.length

theorem trace_nodup {w : List α} (h : Minimal A i g d w) :
    (trace A i g d w).Nodup := by
  induction w with
  | nil => simp [trace]
  | cons x w ih =>
    rw [trace,nodup_cons]
    constructor
    · intro hm
      obtain ⟨u,hu,e⟩ := trace_member A hm
      have := h u (faithful A e)
      rw [length_cons] at this
      omega
    · apply ih
      intro u he
      have := h (x::u) (by rw [run,run,he])
      simpa only [length_cons,Nat.succ_le_succ_iff] using this

theorem minimal_length {w : List α} (h : Minimal A i g d w) :
    w.length < capacity A i g d := by
  have b : ∀ c ∈ trace A i g d w, c ∈ codes A i g d := by
    intro c hc
    obtain ⟨u,_,rfl⟩ := trace_member A hc
    exact contained A _
  have e := sublength (trace_nodup A h) b
  rw [trace_length,capacity_eq] at e
  exact e

theorem minimize (i g d : Nat) (w : List α) :
    ∃ u : List α, Minimal A i g d u ∧ run A i g d u = run A i g d w := by
  suffices aux : ∀ n, ∀ v : List α, v.length=n →
      ∃ u : List α, Minimal A i g d u ∧ run A i g d u = run A i g d v
      from aux w.length w rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv
    by_cases h : Minimal A i g d v
    · exact ⟨v,h,rfl⟩
    have hr : ∃ z : List α, run A i g d z = run A i g d v ∧ z.length < v.length := by
      apply Classical.byContradiction
      intro he
      apply h
      intro z hz
      exact Nat.le_of_not_gt fun hlt => he ⟨z,hz,hlt⟩
    obtain ⟨z,hz,hl⟩ := hr
    obtain ⟨u,hu,eu⟩ := ih z.length (by omega) z rfl
    exact ⟨u,hu,eu.trans hz⟩

theorem bounded_witness (i g d : Nat) :
    (∃ w : List α, Target A i g d w) ↔
      ∃ u : List α, u.length < capacity A i g d ∧ Target A i g d u := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨u,hu,e⟩ := minimize A i g d w
    exact ⟨u,minimal_length A hu,by rw [← correct,e,correct];exact h⟩
  · rintro ⟨u,_,h⟩
    exact ⟨u,h⟩

end Window

/-! ## Counting words of prescribed length -/

namespace Window
open List

variable {α : Type} (A : Alphabet α) [DecidableEq α] {i g d : Nat}

/-- Number of accepting continuations of exactly n steps from a state.
The recursion can be tabulated by remaining length and state. -/
def ways : Nat → State α i g d → Nat
  | 0,s => if accept A s then 1 else 0
  | n+1,s => total A.letters (fun x => ways n (step A x s))

def walk (s : State α i g d) (v : List α) :=
  v.foldl (fun t x => step A x t) s

theorem ways_walk (n : Nat) (s : State α i g d) :
    ways A n s = ((words A n).filter (fun v => accept A (walk A s v))).length := by
  induction n generalizing s with
  | zero => simp [ways,words,walk];split <;> simp_all
  | succ n ih =>
    rw [ways,words,filter_heads]
    apply total_eq
    intro x
    exact ih (step A x s)

theorem walk_reverse (v w : List α) (i g d : Nat) :
    walk A (run A i g d w) v = run A i g d (v.reverse ++ w) := by
  induction v generalizing w with
  | nil => simp [walk]
  | cons x v ih =>
    rw [reverse_cons,append_assoc,singleton_append]
    exact ih (x::w)

/-- Enumerate candidate sources in the order used by the transition process. -/
def sources (n : Nat) := (words A n).map List.reverse

omit [DecidableEq α] in
theorem mem_sources (v : List α) (n : Nat) : v ∈ sources A n ↔ v.length=n := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_map.mp h
    rw [length_reverse]
    exact (mem_words _ _ _).mp hu
  · intro h
    exact mem_map.mpr ⟨v.reverse,by simp [h],reverse_reverse v⟩

omit [DecidableEq α] in
theorem sources_distinct (n : Nat) : (sources A n).Nodup := by
  have aux (l : List (List α)) (hl : l.Nodup) : (l.map List.reverse).Nodup := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨hx,hl⟩ := nodup_cons.mp hl
      rw [map_cons,nodup_cons]
      refine ⟨?_,ih hl⟩
      intro h
      obtain ⟨y,hy,he⟩ := mem_map.mp h
      have eq := congrArg List.reverse he
      rw [reverse_reverse,reverse_reverse] at eq
      exact hx (eq ▸ hy)
  exact aux _ (words_distinct _ _)

def test (i g d : Nat) (w : List α) := accept A (run A i g d w)

def solutions (i g d n : Nat) := (sources A n).filter (test A i g d)

theorem mem_solutions (w : List α) (i g d n : Nat) :
    w ∈ solutions A i g d n ↔ w.length=n ∧ Target A i g d w := by
  rw [solutions,mem_filter,mem_sources,test,correct]

theorem solutions_distinct (i g d n : Nat) : (solutions A i g d n).Nodup :=
  filter_sublist.nodup (sources_distinct A n)

def count (i g d n : Nat) := ways A n (init A i g d)

/-- The state recurrence counts source words exactly, without multiplicity. -/
theorem count_eq (i g d n : Nat) : count A i g d n = (solutions A i g d n).length := by
  rw [count,ways_walk,solutions,sources,filter_map,length_map]
  have h : (fun v : List α => accept A (walk A (init A i g d) v)) =
      (test A i g d) ∘ List.reverse := by
    funext v
    have e := walk_reverse A v [] i g d
    rw [append_nil,run] at e
    rw [e];rfl
  rw [h]

def Possible (i g d n : Nat) : Prop :=
  ∃ w, List.length w=n ∧ Target A i g d w

theorem count_pos (i g d n : Nat) : 0 < count A i g d n ↔ Possible A i g d n := by
  rw [count_eq]
  constructor
  · intro h
    cases e : solutions A i g d n with
    | nil => rw [e] at h; simp at h
    | cons x v => exact ⟨x,(mem_solutions A _ _ _ _ _).mp (by rw [e];simp)⟩
  · rintro ⟨w,hl,hw⟩
    have := (mem_solutions A _ _ _ _ _).mpr ⟨hl,hw⟩
    cases e : solutions A i g d n with
    | nil => rw [e] at this; simp at this
    | cons x v => simp

end Window

/-! ## The profile at absolute lengths and a descent argument -/

namespace Window
open List
variable {α : Type}

/-- Equality in a monotone sum forces equality in every position. -/
theorem compare_total (l : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    total l f ≤ total l g ∧ (total l f = total l g → ∀ x ∈ l, f x=g x) := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    rw [total_cons,total_cons]
    have := h x
    refine ⟨by omega,?_⟩
    intro e y hy
    rcases mem_cons.mp hy with rfl|hy
    · omega
    exact ih.2 (by omega) y hy

theorem sum_bound (l : List α) (f : α → Nat) (m : Nat) (h : ∀ x, f x ≤ m) :
    total l f ≤ l.length*m := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    rw [total_cons,length_cons,Nat.succ_mul]
    have := h x
    omega

variable (A : Alphabet α) [DecidableEq α] {k d : Nat} {u v : List α}

/-- All columns at fixed absolute lengths through k. This second representation
is used to control the possible lengths of a source. -/
def entry (w : List α) (d r : Nat) (x : α) := clip d (row A w r x)

def Same (k d : Nat) (u v : List α) : Prop :=
  ∀ r, r < k → ∀ x, entry A u d r x = entry A v d r x

def mass (w : List α) (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass w d k + total A.letters (entry A w d k)

theorem same_total (w : List α) (d r : Nat) :
    clip d (total A.letters (entry A w d r)) = clip d (missing A w (r+1)) := by
  rw [missing_succ]
  exact clipped_total d (fun _ => rfl)

theorem same_missing (h : Same A k d u v) {r : Nat} (hr : r ≤ k) :
    clip d (missing A u r) = clip d (missing A v r) := by
  cases r with
  | zero => rw [missing_zero,missing_zero]
  | succ r =>
    rw [← same_total,← same_total,funext (h r (by omega))]

theorem same_cons (h : Same A k d u v) (y : α) : Same A k d (y::u) (y::v) := by
  intro r hr x
  by_cases e : x=y
  · rw [entry,entry,update_row,update_row,if_pos e,if_pos e]
    exact same_missing A h (by omega)
  · rw [entry,entry,update_row,update_row,if_neg e,if_neg e]
    exact h r hr x

theorem same_target {i g : Nat} (h : Same A (i+g+1) d u v) :
    Target A i g d u → Target A i g d v := by
  rintro ⟨⟨hu,hp⟩,hd⟩
  have e := same_missing A h (show i ≤ i+g+1 by omega)
  have f := same_missing A h (show i+1 ≤ i+g+1 by omega)
  have t := same_missing A h (Nat.le_refl _)
  unfold clip at *
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem decreasing (w : List α) (y : α) (d r : Nat) (x : α) :
    entry A (y::w) d r x ≤ entry A w d r x := by
  rw [entry,entry,update_row]
  have := row_lower A w r x
  unfold clip
  split <;> omega

theorem mass_step (w : List α) (y : α) (k d : Nat) :
    mass A (y::w) d k ≤ mass A w d k ∧
    (mass A (y::w) d k = mass A w d k → Same A k d (y::w) w) := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,fun _ r hr => by omega⟩
  | succ k ih =>
    have e := compare_total A.letters _ _ (decreasing A w y d k)
    rw [mass,mass]
    refine ⟨by omega,?_⟩
    intro he r hr x
    by_cases eq : r=k
    · subst r
      exact e.2 (by omega) x (A.complete x)
    exact ih.2 (by omega) r (by omega) x

theorem initial_mass (k d : Nat) : mass A [] d k ≤ k*(A.letters.length*(d+1)) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    have e := sum_bound A.letters (entry A [] d k) (d+1)
      (by intro x;unfold entry clip;omega)
    rw [mass,Nat.succ_mul]
    omega

/-- If the word outlasts strict descent, a single position may be
deleted or duplicated without changing the absolute clipped profile. -/
theorem edit (w : List α) (k d : Nat) :
    w.length + mass A w d k ≤ mass A [] d k ∨
    ∃ u v : List α, u.length+1=w.length ∧ v.length=w.length+1 ∧
      Same A k d w u ∧ Same A k d w v := by
  induction w with
  | nil => exact .inl (by simp)
  | cons x w ih =>
    rcases ih with hl|⟨u,v,hu,hv,eu,ev⟩
    · have hm := mass_step A w x k d
      by_cases he : mass A (x::w) d k=mass A w d k
      · have hs := hm.2 he
        have hr := same_cons A hs x
        exact .inr ⟨w,x::x::w,rfl,rfl,hs,fun r h y => (hr r h y).symm⟩
      exact .inl (by rw [length_cons];omega)
    · exact .inr ⟨x::u,x::v,by simp [hu],by simp [hv],same_cons A eu x,same_cons A ev x⟩

end Window

/-! ## The length cutoff and unrestricted decision theorem -/

namespace Window
open List
variable {α : Type} (A : Alphabet α) [DecidableEq α] {i g d n : Nat}

def budget (i g d : Nat) := (i+g+1)*(A.letters.length*(d+1))

theorem neighbors (hw : Possible A i g d n) (hn : budget A i g d < n) :
    Possible A i g d (n-1) ∧ Possible A i g d (n+1) := by
  obtain ⟨w,rfl,h⟩ := hw
  rcases edit A w (i+g+1) d with he|⟨u,v,hu,hv,eu,ev⟩
  · have := initial_mass A (i+g+1) d
    unfold budget at hn
    omega
  · exact ⟨⟨u,by omega,same_target A eu h⟩,⟨v,hv,same_target A ev h⟩⟩

/-- Occurrence at lengths strictly greater than the budget is constant. -/
theorem tail_step (hn : budget A i g d < n) :
    Possible A i g d (n+1) ↔ Possible A i g d n := by
  constructor
  · intro h
    exact (neighbors A h (by omega)).1
  · intro h
    exact (neighbors A h hn).2

theorem stable_tail (i g d t : Nat) :
    Possible A i g d (budget A i g d+1+t) ↔ Possible A i g d (budget A i g d+1) := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih => exact (tail_step A (n:=budget A i g d+1+t) (by omega)).trans ih

theorem tail_at {n : Nat} (hn : budget A i g d < n) :
    Possible A i g d n ↔ Possible A i g d (budget A i g d+1) := by
  have h := stable_tail A i g d (n-(budget A i g d+1))
  rwa [show budget A i g d+1+(n-(budget A i g d+1))=n by omega] at h

/-- No search beyond a linear budget in the requested deficit is necessary. -/
theorem small (i g d : Nat) :
    (∃ w, Target A i g d w) ↔ ∃ n, n ≤ budget A i g d ∧ Possible A i g d n := by
  constructor
  · rintro ⟨w,h⟩
    have h0 : Possible A i g d w.length := ⟨w,rfl,h⟩
    by_cases hs : w.length ≤ budget A i g d
    · exact ⟨_,hs,h0⟩
    have hp := (tail_at A (show budget A i g d < w.length by omega)).mp h0
    exact ⟨_,Nat.le_refl _,(neighbors A hp (by omega)).1⟩
  · rintro ⟨_,_,w,_,h⟩
    exact ⟨w,h⟩

def checkAny (i g d : Nat) :=
  (List.range (budget A i g d + 1)).any (fun n => decide (0 < count A i g d n))

theorem check_any (i g d : Nat) :
    checkAny A i g d = true ↔ ∃ w, Target A i g d w := by
  rw [checkAny,any_eq_true,small]
  simp only [mem_range,Nat.lt_succ_iff,decide_eq_true_eq,count_pos]

/-- Over a finite alphabet, unbounded length is equivalent to infinitely
many words. Here the predicate states unbounded length directly. -/
def Unbounded (i g d : Nat) : Prop :=
  ∀ b : Nat, ∃ w, b ≤ List.length w ∧ Target A i g d w

theorem unbounded_iff (i g d : Nat) :
    Unbounded A i g d ↔ 0 < count A i g d (budget A i g d+1) := by
  rw [count_pos]
  constructor
  · intro h
    obtain ⟨w,hl,hw⟩ := h (budget A i g d+1)
    exact (tail_at A (show budget A i g d < w.length by omega)).mp ⟨w,rfl,hw⟩
  · intro h b
    obtain ⟨w,hl,hw⟩ := (stable_tail A i g d b).mpr h
    exact ⟨w,by omega,hw⟩

/-- Exact reachability in the parameters of the inverse problem.
The target length k is not required to be the first missing length. -/
theorem inverse (i k d : Nat) (hk : i < k) :
    checkAny A i (k-i-1) d = true ↔
    ∃ w : List α, (∀ v : List α, v.length=i → v <+ w) ∧
      0 < missing A w (i+1) ∧ missing A w k = d := by
  rw [check_any]
  simp only [Target,Exact,universal,show i+(k-i-1)+1=k by omega,and_assoc]

end Window

/-! ## Finite totals, infinite families and early rejection -/

namespace Window
open List
variable {α : Type} (A : Alphabet α) [DecidableEq α]

/-- All solutions whose source length is strictly less than n. -/
def through (i g d : Nat) : Nat → List (List α)
  | 0 => []
  | n+1 => through i g d n ++ solutions A i g d n

def subtotal (i g d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => subtotal i g d n + count A i g d n

theorem subtotal_eq (i g d n : Nat) :
    subtotal A i g d n = (through A i g d n).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [subtotal,through,length_append,ih,count_eq]

theorem mem_through (i g d n : Nat) (w : List α) :
    w ∈ through A i g d n ↔ w.length < n ∧ Target A i g d w := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    rw [through,mem_append,ih,mem_solutions,← or_and_right]
    exact and_congr (by omega) Iff.rfl

theorem through_distinct (i g d n : Nat) : (through A i g d n).Nodup := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    rw [through,nodup_append]
    refine ⟨ih,solutions_distinct _ _ _ _ _,?_⟩
    intro x hx y hy e
    subst y
    have h := ((mem_through A _ _ _ _ _).mp hx).1
    have h' := ((mem_solutions A _ _ _ _ _).mp hy).1
    omega

/-- If the tail test vanishes, the finite count is the sum through the budget. -/
theorem finite_total (i g d : Nat) (hz : count A i g d (budget A i g d+1)=0) :
    ∃ l : List (List α), l.Nodup ∧ (∀ w, w ∈ l ↔ Target A i g d w) ∧
        l.length = subtotal A i g d (budget A i g d+1) := by
  refine ⟨_,through_distinct A i g d (budget A i g d+1),?_,(subtotal_eq _ _ _ _ _).symm⟩
  intro w
  rw [mem_through]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_cases hl : w.length ≤ budget A i g d
  · omega
  have e := (tail_at A (show budget A i g d < w.length by omega)).mp ⟨w,rfl,h⟩
  have := (count_pos _ _ _ _ _).mpr e
  omega

omit [DecidableEq α] in
theorem long_member {l : List (List α)} {v : List α} (h : v ∈ l) :
    v.length ≤ total l List.length := total_lower h

/-- Positivity on the first length after the budget excludes any finite listing. -/
theorem infinite_total (i g d : Nat) (hp : 0 < count A i g d (budget A i g d+1))
    (l : List (List α)) : ∃ w, Target A i g d w ∧ w ∉ l := by
  obtain ⟨w,hl,hw⟩ := (unbounded_iff A i g d).mpr hp (total l List.length + 1)
  exact ⟨w,hw,fun h => by have := long_member h; omega⟩

omit [DecidableEq α] in
theorem sum_lower (l : List α) (f : α → Nat) (m : Nat) (h : ∀ x, m ≤ f x) :
    l.length*m ≤ total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    rw [total_cons,length_cons,Nat.succ_mul]
    have := h x
    omega

theorem growth (w : List α) (r : Nat) :
    A.letters.length * missing A w r ≤ missing A w (r+1) := by
  rw [missing_succ]
  exact sum_lower _ _ _ (row_lower _ _ _)

theorem gap_bound {w : List α} {i : Nat} (he : Exact A w i) (g : Nat) :
    A.letters.length ^ g ≤ missing A w (i+g+1) := by
  induction g with
  | zero => rw [Nat.pow_zero,Nat.add_zero];exact he.2
  | succ g ih =>
    rw [Nat.pow_succ,Nat.mul_comm,← Nat.add_assoc i g 1]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (growth A w _)

theorem reject_small (i g d : Nat) (h : d < A.letters.length^g) :
    checkAny A i g d = false := by
  by_cases e : checkAny A i g d = true
  · obtain ⟨w,he,hd⟩ := (check_any A i g d).mp e
    have := gap_bound A he g
    omega
  exact Bool.eq_false_iff.mpr e

end Window

/-! ## Removing the index counter by composition of relations -/

namespace Window
variable {α : Type} (A : Alphabet α) [DecidableEq α] {g d : Nat}

/-- Forget the index counter and label each edge by whether it shifts. -/
def inc (B : Table α g d) (y : α) : Nat :=
  if total A.letters (get (write A B y) 0)=0 then 1 else 0

def move (B : Table α g d) (y : α) : Table α g d :=
  if inc A B y=1 then shift (write A B y) else write A B y

def Match (w : List α) (j : Nat) (B : Table α g d) : Prop :=
  Exact A w j ∧ Tracks A w j B

theorem push {w : List α} {j : Nat} {B : Table α g d} (h : Match A w j B) (y : α) :
    Match A (y::w) (j+inc A B y) (move A B y) := by
  obtain ⟨hw,hb⟩ := h
  have ht := write_ok A hw hb y
  by_cases e : total A.letters (get (write A B y) 0)=0
  · have he := (column_zero A ht).mp e
    have hh : inc A B y=1 := if_pos e
    rw [move,hh,if_pos rfl]
    exact ⟨increase A hw y he,shift_ok A hw y ht he⟩
  · have he := mt (column_zero A ht).mpr e
    have hh : inc A B y=0 := if_neg e
    rw [move,hh,if_neg (by decide : ¬(0:Nat)=1)]
    exact ⟨⟨stays A hw y,Nat.pos_of_ne_zero he⟩,ht⟩

/-- Reflexive transitive closure of zero-shift edges. -/
inductive Idle : Table α g d → Table α g d → Prop
  | refl (B) : Idle B B
  | more {B C} (y : α) : Idle B C → inc A C y=0 → Idle B (move A C y)

/-- One shift followed by any number of nonshifting steps. -/
def layer (B C : Table α g d) := ∃ y, inc A B y=1 ∧ Idle A (move A B y) C

def origin (g d : Nat) : Table α g d := (init A 0 g d).2

/-- The initial zero closure followed by j copies of the same relation. -/
def reach : Nat → Table α g d → Prop
  | 0,B => Idle A (origin A g d) B
  | j+1,B => ∃ C, reach j C ∧ layer A C B

theorem idle_sound {B C : Table α g d} (h : Idle A B C) (j : Nat)
    (he : ∃ w, Match A w j B) : ∃ w, Match A w j C := by
  induction h with
  | refl => exact he
  | more y _ e ih =>
    obtain ⟨w,hw⟩ := ih
    have := push A hw y
    rw [e] at this
    exact ⟨_,this⟩

theorem reach_sound {B : Table α g d} {j : Nat} (h : reach A j B) :
    ∃ w, Match A w j B := by
  induction j generalizing B with
  | zero =>
    have e := start_ok A 0 g d
    exact idle_sound A h 0 ⟨[],e.1,e.2.2⟩
  | succ j ih =>
    rw [reach] at h
    obtain ⟨C,hc,y,hy,hb⟩ := h
    obtain ⟨w,hw⟩ := ih hc
    have e := push A hw y
    rw [hy] at e
    exact idle_sound A hb _ ⟨_,e⟩

theorem reach_step {B : Table α g d} {j : Nat} (h : reach A j B) (y : α) :
    reach A (j+inc A B y) (move A B y) := by
  by_cases e : inc A B y=1
  · rw [e,reach]
    exact ⟨B,h,y,e,.refl _⟩
  have he : inc A B y=0 := by unfold inc at *;split at e <;> simp_all
  rw [he,Nat.add_zero]
  cases j with
  | zero =>
    rw [reach] at h ⊢
    exact .more y h he
  | succ j =>
    rw [reach] at h ⊢
    obtain ⟨C,hc,z,hz,hb⟩ := h
    exact ⟨C,hc,z,hz,.more y hb he⟩

theorem reach_complete (g d : Nat) (w : List α) :
    ∃ j, ∃ B : Table α g d, Match A w j B ∧ reach A j B := by
  induction w with
  | nil =>
    have e := start_ok A 0 g d
    exact ⟨0,origin A g d,⟨e.1,e.2.2⟩,by rw [reach];exact .refl _⟩
  | cons y v ih =>
    obtain ⟨j,B,hw,hr⟩ := ih
    exact ⟨_,_,push A hw y,reach_step A hr y⟩

/-- Relative-table test. The relation being powered is independent of i. -/
theorem relative (i g d : Nat) :
    (∃ w, Target A i g d w) ↔
    ∃ B : Table α g d, reach A i B ∧ clip d (total A.letters (get B g))=d := by
  constructor
  · rintro ⟨w,he,hd⟩
    obtain ⟨j,B,h,hr⟩ := reach_complete A g d w
    have := unique A h.1 he
    subst j
    exact ⟨B,hr,by rw [sum_ok A h.2 (Nat.le_refl _),clipped_exact,hd]⟩
  · rintro ⟨B,hr,hb⟩
    obtain ⟨w,he,hw⟩ := reach_sound A hr
    rw [sum_ok A hw (Nat.le_refl _),clipped_exact] at hb
    exact ⟨w,he,hb⟩

end Window

/-! ## Constructing small deficits for large alphabets -/

namespace Window
open List
variable {α : Type} (A : Alphabet α) [DecidableEq α]

omit [DecidableEq α] in
theorem only_value (l : List α) (hl : l.Nodup) (f : α → Nat)
    (x : α) (d : Nat) (hx : x ∈ l) (hd : f x=d) (h : ∀ y, y ≠ x → f y=0) :
    total l f=d := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := nodup_cons.mp hl
    rw [total_cons]
    rcases mem_cons.mp hx with e|hx'
    · subst z
      have hz' : ∀ y ∈ l, f y=0 := fun y hy => h y (by intro eq;subst y;exact hz hy)
      rw [hd,total_zero.mpr hz',Nat.add_zero]
    · rw [h z (by intro eq;subst z;exact hz hx'),Nat.zero_add,ih hl hx']

omit [DecidableEq α] in
theorem sum_append (l u : List α) (f : α → Nat) :
    total (l ++ u) f = total l f + total u f := by simp [total]

omit [DecidableEq α] in
theorem sum_ones (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x=1) :
    total l f=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total_cons,h x (by simp),ih (fun y hy => h y (mem_cons_of_mem _ hy)),length_cons]
    omega

theorem base_omissions (d : Nat) (hd : d ≤ A.letters.length) :
    missing A (A.letters.drop d) 1 = d := by
  let l := A.letters.take d
  let v := A.letters.drop d
  have e : l++v=A.letters := take_append_drop _ _
  have nd : (l++v).Nodup := e.symm ▸ A.distinct
  have he : ∀ x ∈ l, row A v 0 x=1 := by
    intro x hx
    have hn : x ∉ v := fun hm => (nodup_append.mp nd).2.2 x hx x hm rfl
    simp [row,words,absent,hn]
  have hv : ∀ x ∈ v, row A v 0 x=0 := by
    intro x hx
    simp [row,words,absent,hx]
  change missing A v (0+1)=d
  rw [missing_succ,← e,sum_append,sum_ones _ _ he,total_zero.mpr hv,Nat.add_zero]
  exact (length_take).trans (Nat.min_eq_left hd)

theorem no_change {x : α} {u : List α} (hx : x ∉ u) (w : List α) (n : Nat) :
    row A (u++w) n x = row A w n x := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    simp only [mem_cons,not_or] at hx
    rw [cons_append,update_row,if_neg hx.1,ih hx.2]

theorem has_letter {x : α} {u w : List α} {n : Nat}
    (hx : x ∈ u) (h : missing A w n=0) : row A (u++w) n x=0 := by
  induction u with
  | nil => simp at hx
  | cons y u ih =>
    rw [cons_append,update_row]
    by_cases e : x=y
    · rw [if_pos e,universal]
      intro v hv
      exact ((universal _ _ _).mp h v hv).trans (sublist_append_right _ _)
    rw [if_neg e]
    exact ih ((mem_cons.mp hx).resolve_left e)

theorem full_block {u w : List α} {n : Nat}
    (hu : ∀ x, x ∈ u) (h : missing A w n=0) : missing A (u++w) (n+1)=0 := by
  rw [missing_succ,all_zero]
  exact fun x => has_letter A (hu x) h

/-- Let P list every letter except x. Prefixing P P x raises the index by one
and preserves the number of shortest absent words. -/
theorem preserve {w : List α} {i d : Nat} (hw : Target A i 0 d w) :
    ∃ v, Target A (i+1) 0 d v := by
  let x := A.first
  let P := A.letters.filter (fun y => decide (y ≠ x))
  have hp (y : α) : y ∈ P ↔ y ≠ x := by simp [P,A.complete]
  have hx : x ∉ P := by simp [hp]
  have hc : ∀ y, y ∈ P++[x] := by
    intro y
    by_cases h : y=x
    · simp [h]
    exact mem_append.mpr (.inl ((hp y).mpr h))
  have h1 := full_block A hc hw.1.1
  rw [append_assoc,singleton_append] at h1
  let v := P ++ (P ++ x::w)
  have h2 : missing A v (i+1)=0 := by
    rw [universal]
    intro u hu
    exact ((universal _ _ _).mp h1 u hu).trans (sublist_append_right _ _)
  have h3 : missing A v (i+1+1)=d := by
    rw [missing_succ]
    apply only_value _ A.distinct _ x _ (A.complete x)
    · unfold v
      rw [no_change A hx,no_change A hx,update_row,if_pos rfl]
      exact hw.2
    · intro y hy
      exact has_letter A ((hp y).mpr hy) h1
  have pos : 0 < d := by rw [← hw.2];exact hw.1.2
  exact ⟨v,⟨h2,by omega⟩,h3⟩

theorem small_deficit (i d : Nat) (hd : 0 < d) (hle : d ≤ A.letters.length) :
    ∃ w, Target A i 0 d w := by
  induction i with
  | zero =>
    have h := base_omissions A d hle
    exact ⟨A.letters.drop d,⟨missing_zero A _,by rw [h];exact hd⟩,h⟩
  | succ i ih =>
    obtain ⟨w,hw⟩ := ih
    exact preserve A hw

/-- In the remaining cases with positive deficit, the alphabet or gap can
be rejected or bounded only in terms of the target count. -/
theorem parameter_reduction (i g d : Nat) (hd : 0 < d) :
    (∃ w, Target A i g d w) ↔
      (g=0 ∧ d ≤ A.letters.length) ∨
      (A.letters.length ≤ d ∧ A.letters.length^g ≤ d ∧
       ∃ B : Table α g d, reach A i B ∧ clip d (total A.letters (get B g))=d) := by
  constructor
  · rintro ⟨w,h⟩
    have hg := gap_bound A h.1 g
    rw [h.2] at hg
    by_cases e : d ≤ A.letters.length ∧ g=0
    · exact .inl ⟨e.2,e.1⟩
    have hs : A.letters.length ≤ d := by
      cases g with
      | zero => omega
      | succ g =>
        by_cases z : A.letters.length=0
        · omega
        have hp : 0 < A.letters.length := by omega
        have p : 0 < A.letters.length^g := Nat.pow_pos hp
        have := Nat.mul_le_mul_right A.letters.length p
        rw [Nat.pow_succ] at hg
        rw [Nat.one_mul] at this
        omega
    exact .inr ⟨hs,hg,(relative A i g d).mp ⟨w,h⟩⟩
  · rintro (⟨rfl,he⟩|⟨_,_,h⟩)
    · exact small_deficit A i d hd he
    · exact (relative A i g d).mpr h

end Window

/-! ## A counterexample to discarding the guard -/

namespace Window

def two : Alphabet Bool where
  letters := [false,true]
  distinct := by decide
  complete := by intro x;cases x <;> decide
  first := false

/-- At gap one, the first column alone cannot determine the next count.
The suffixes a and aa agree at length one. The prefixes ba and baa
both have index one, with three and two omissions at length two. -/
theorem guard_example :
    Exact two [false] 0 ∧ Exact two [false,false] 0 ∧
    (∀ x, row two [false] 0 x = row two [false,false] 0 x) ∧
    Target two 1 0 3 [true,false] ∧ Target two 1 0 2 [true,false,false] := by
  refine ⟨by unfold Exact;decide,by unfold Exact;decide,?_,?_,?_⟩
  · intro x;cases x <;> decide
  · unfold Target Exact;decide
  · unfold Target Exact;decide

end Window

/-! ## Inspection -/

#print Window.missing
#print Window.Exact
#print Window.Target
#print Window.State
#print Window.capacity
#print Window.Good
#print Window.Tracks
#print Window.accept
#print Window.budget
#print Window.Possible
#print Window.Unbounded
#check Window.words_distinct
#check Window.universal
#check Window.correct
#check Window.contained
#check Window.faithful
#check Window.capacity_eq
#check Window.bounded_witness
#check Window.solutions_distinct
#check Window.mem_solutions
#check Window.count_eq
#check Window.stable_tail
#check Window.inverse
#check Window.unbounded_iff
#check Window.finite_total
#check Window.infinite_total
#check Window.reject_small
#check Window.relative
#check Window.small_deficit
#check Window.parameter_reduction
#check Window.guard_example
#print axioms Window.total_cons
#print axioms Window.total_eq
#print axioms Window.total_zero
#print axioms Window.total_lower
#print axioms Window.heads_cons
#print axioms Window.head_distinct
#print axioms Window.heads_distinct
#print axioms Window.heads_length
#print axioms Window.words_distinct
#print axioms Window.words_count
#print axioms Window.mem_words
#print axioms Window.filter_heads
#print axioms Window.missing_succ
#print axioms Window.missing_zero
#print axioms Window.universal
#print axioms Window.all_zero
#print axioms Window.empty_row
#print axioms Window.keep
#print axioms Window.update_row
#print axioms Window.filter_le
#print axioms Window.row_lower
#print axioms Window.mono_step
#print axioms Window.mono
#print axioms Window.unique
#print axioms Window.exact_empty
#print axioms Window.stays
#print axioms Window.refreshed
#print axioms Window.increase
#print axioms Window.clipped_add
#print axioms Window.clipped_total
#print axioms Window.clipped_zero
#print axioms Window.clipped_exact
#print axioms Window.get_bound
#print axioms Window.get_le
#print axioms Window.start_ok
#print axioms Window.write_ok
#print axioms Window.sum_ok
#print axioms Window.column_zero
#print axioms Window.shift_ok
#print axioms Window.advance
#print axioms Window.run_ok
#print axioms Window.correct
#print axioms Window.fin_mem
#print axioms Window.vectors_length
#print axioms Window.vectors_mem
#print axioms Window.pairs_length
#print axioms Window.pair_mem
#print axioms Window.capacity_eq
#print axioms Window.contained
#print axioms Window.faithful
#print axioms Window.sublength
#print axioms Window.trace_length
#print axioms Window.trace_member
#print axioms Window.trace_nodup
#print axioms Window.minimal_length
#print axioms Window.minimize
#print axioms Window.bounded_witness
#print axioms Window.ways_walk
#print axioms Window.walk_reverse
#print axioms Window.mem_sources
#print axioms Window.sources_distinct
#print axioms Window.mem_solutions
#print axioms Window.solutions_distinct
#print axioms Window.count_eq
#print axioms Window.count_pos
#print axioms Window.compare_total
#print axioms Window.sum_bound
#print axioms Window.same_total
#print axioms Window.same_missing
#print axioms Window.same_cons
#print axioms Window.same_target
#print axioms Window.decreasing
#print axioms Window.mass_step
#print axioms Window.initial_mass
#print axioms Window.edit
#print axioms Window.neighbors
#print axioms Window.tail_step
#print axioms Window.stable_tail
#print axioms Window.tail_at
#print axioms Window.small
#print axioms Window.check_any
#print axioms Window.unbounded_iff
#print axioms Window.inverse
#print axioms Window.subtotal_eq
#print axioms Window.mem_through
#print axioms Window.through_distinct
#print axioms Window.finite_total
#print axioms Window.long_member
#print axioms Window.infinite_total
#print axioms Window.sum_lower
#print axioms Window.growth
#print axioms Window.gap_bound
#print axioms Window.reject_small
#print axioms Window.push
#print axioms Window.idle_sound
#print axioms Window.reach_sound
#print axioms Window.reach_step
#print axioms Window.reach_complete
#print axioms Window.relative
#print axioms Window.only_value
#print axioms Window.sum_append
#print axioms Window.sum_ones
#print axioms Window.base_omissions
#print axioms Window.no_change
#print axioms Window.has_letter
#print axioms Window.full_block
#print axioms Window.preserve
#print axioms Window.small_deficit
#print axioms Window.parameter_reduction
#print axioms Window.guard_example
