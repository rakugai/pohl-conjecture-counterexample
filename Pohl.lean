/-!
A counterexample to the one-sided factorization-chain inequality
in S. Pohl's OEIS A400007 (comparison sequence A400943).
https://oeis.org/A400007 and https://oeis.org/A400943
Lean 4.19.0, Init only. AI-assisted discovery and formalization.
The search procedure is not part of the trusted proof.
-/
namespace Pohl

/-- A length L chain. Index 0 is a sentinel. In particular k=1 starts at
d₁ ≥ 2, e₁ ≥ 1, and k=2 starts at d₁ ≥ 2, e₁ ≥ 2. -/
def Chain (n k L : Nat) (d e : Nat → Nat) : Prop :=
  d 0 = 0 ∧ e 0 = 0 ∧ ∀ i, i < L →
    d (i+1) * e (i+1) = (i+1) * n ∧
    d i + 2 ≤ d (i+1) ∧ e i + k ≤ e (i+1)

def Attains (n k L : Nat) := ∃ d e, Chain n k L d e

def Longest (n k L : Nat) : Prop :=
  Attains n k L ∧ ∀ m, Attains n k m → m ≤ L

def Composite (n : Nat) := ∃ x y : Nat, 1 < x ∧ 1 < y ∧ n = x*y

def Conjecture : Prop := ∀ n : Nat, Composite n →
  ∀ a b : Nat, Longest n 1 a → Longest n 2 b → a ≤ 2*b+1

def N := 126936978565

def factors : List Nat := [5,97,197,443,2999]

def product : List Nat → Nat
  | [] => 1
  | p::ps => p * product ps

theorem decomposition : product factors = N := by decide

/-- A trial-division certificate for the five factors of N. -/
def test (p : Nat) : Bool :=
  decide (1<p ∧ p<57*57) &&
  (List.range 55).all (fun i => decide (p ≤ i+2 ∨ p%(i+2) ≠ 0))

theorem checked : factors.all test = true := by decide +kernel

theorem prime_divisor {p d : Nat} (h : test p = true) (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  have h' := Bool.and_eq_true_iff.mp h
  have small := of_decide_eq_true h'.1
  have noSmall : ∀ x, x ∣ p → 2 ≤ x → x < p → 57 ≤ x := by
    intro x hx hl hu
    by_cases h57 : 57 ≤ x
    · exact h57
    have t := List.all_eq_true.mp h'.2 (x-2) (List.mem_range.mpr (by omega))
    have v := of_decide_eq_true t
    rw [Nat.sub_add_cancel hl] at v
    have := Nat.dvd_iff_mod_eq_zero.mp hx
    omega
  by_cases d1 : d=1
  · exact Or.inl d1
  by_cases dp : d=p
  · exact Or.inr dp
  obtain ⟨q,hq⟩ := hd
  have h0 : d ≠ 0 := by intro e; simp [e] at hq; omega
  have h1 : q ≠ 0 := by intro e; simp [e] at hq; omega
  have h2 : q ≠ 1 := by intro e; simp [e] at hq; omega
  have u := Nat.mul_lt_mul_of_pos_right (show 1<d by omega) (show 0<q by omega)
  have v := Nat.mul_lt_mul_of_pos_left (show 1<q by omega) (show 0<d by omega)
  rw [Nat.one_mul] at u
  rw [Nat.mul_one] at v
  have a := noSmall d ⟨q,hq⟩ (by omega) (by omega)
  have b := noSmall q ⟨d,by rw [Nat.mul_comm,hq]⟩ (by omega) (by omega)
  have := Nat.mul_le_mul a b
  omega

/-- Each divisor of N is a subproduct, by Nat.dvd_mul. -/
def subsets : List Nat → List Nat
  | [] => [1]
  | p::ps => let s := subsets ps; s ++ s.map (p*·)

theorem complete {ps : List Nat} (ck : ps.all test = true) {d : Nat}
    (hd : d ∣ product ps) : d ∈ subsets ps := by
  induction ps generalizing d with
  | nil => exact List.mem_singleton.mpr (Nat.eq_one_of_dvd_one hd)
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true_iff] at ck
    rw [product] at hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
    have t := ih ck.2 hy
    rw [subsets]
    apply List.mem_append.mpr
    rcases prime_divisor ck.1 hx with h|h
    · left; simpa [h] using t
    · right; exact List.mem_map.mpr ⟨y,t,by rw [h]⟩

def candidates (j : Nat) : List Nat :=
  ((List.range (j+1)).filter (fun t => decide (0 < t ∧ j%t = 0))).flatMap
    (fun t => (subsets factors).map (t*·))

theorem all_candidates {d e j : Nat} (hj : 0<j) (eq : d*e=j*N) :
    d ∈ candidates j := by
  have hd : d ∣ j*N := ⟨e,eq.symm⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
  have b := Nat.le_of_dvd hj hx
  have a : 0 < x := by
    cases x with
    | zero => simp at hx; omega
    | succ x => omega
  rw [← decomposition] at hy
  refine List.mem_flatMap.mpr ⟨x,?_,List.mem_map.mpr ⟨y,complete checked hy,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    decide_eq_true ⟨a,Nat.dvd_iff_mod_eq_zero.mp hx⟩⟩

/-- If S contains every reachable first coordinate at step j, then step
contains every reachable first coordinate at step j+1. We use 0/0=0
only for the sentinel (0,0). Duplicates in the candidate list are harmless. -/
def step (k j : Nat) (S : List Nat) : List Nat :=
  (candidates (j+1)).filter (fun x =>
    S.any (fun y => decide (y+2 ≤ x ∧ j*N/y+k ≤ (j+1)*N/x)))

theorem advance {d e : Nat → Nat} {k L j : Nat}
    (h : Chain N k L d e) (hj : j<L) {S : List Nat} (hs : d j ∈ S) :
    d (j+1) ∈ step k j S := by
  have div (i : Nat) (hi : i ≤ L) : i*N/d i = e i := by
    cases i with
    | zero => simp [h.1,h.2.1]
    | succ i =>
      have u := h.2.2 i hi
      exact Nat.div_eq_of_eq_mul_right (by omega) u.1.symm
  have u := h.2.2 j hj
  refine List.mem_filter.mpr ⟨all_candidates (Nat.succ_pos _) u.1,?_⟩
  refine List.any_eq_true.mpr ⟨d j,hs,?_⟩
  simp only [div j (by omega),div (j+1) hj]
  exact decide_eq_true u.2

def reach (k : Nat) : Nat → List Nat
  | 0 => [0]
  | j+1 => step k j (reach k j)

theorem exhaustive {d e : Nat → Nat} {k L : Nat}
    (h : Chain N k L d e) : ∀ j, j ≤ L → d j ∈ reach k j := by
  intro j
  induction j with
  | zero => intro; simp [reach,h.1]
  | succ j ih =>
    intro hj
    exact advance h hj (ih (by omega))

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem no_four : reach 2 4 = [] := by decide +kernel
theorem no_nine : reach 1 9 = [] := by decide +kernel

theorem blocked {k m : Nat} (stop : reach k m = []) {L : Nat}
    (h : Attains N k L) : L < m := by
  obtain ⟨d,e,c⟩ := h
  by_cases hle : m ≤ L
  · have hs := exhaustive c m hle
    rw [stop] at hs
    exact False.elim (List.not_mem_nil hs)
  · omega

def firsts : List Nat :=
  [0,290903,429710,436355,581806,590803,644565,668815,698168]
def seconds : List Nat :=
  [0,436355,590803,872709,872710,1074275,1181606,1328557,1454515]

theorem length_eight : Attains N 1 8 := by
  refine ⟨fun i => firsts[i]?.getD 0, fun i => seconds[i]?.getD 0, rfl, rfl, ?_⟩
  intro i hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem length_three : Attains N 2 3 := by
  refine ⟨fun i => ([0,443,485,591] : List Nat)[i]?.getD 0,
    fun i => ([0,286539455,523451458,644350145] : List Nat)[i]?.getD 0, rfl, rfl, ?_⟩
  intro i hi
  have cases : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

theorem one_sided : Longest N 1 8 :=
  ⟨length_eight,fun _ h => Nat.le_of_lt_succ (blocked no_nine h)⟩

theorem two_sided : Longest N 2 3 :=
  ⟨length_three,fun _ h => Nat.le_of_lt_succ (blocked no_four h)⟩

theorem composite_N : Composite N :=
  ⟨290903,436355,by decide,by decide,by decide⟩

theorem counterexample :
    Composite 126936978565 ∧
    Longest 126936978565 1 8 ∧ Longest 126936978565 2 3 ∧ 2*3+1 < (8:Nat) :=
  ⟨composite_N,one_sided,two_sided,by decide⟩

theorem pohl_false : ¬ Conjecture := by
  intro h
  have := h N composite_N 8 3 one_sided two_sided
  omega

end Pohl
#print axioms Pohl.no_four
#print axioms Pohl.no_nine
#print axioms Pohl.counterexample
#print axioms Pohl.pohl_false

