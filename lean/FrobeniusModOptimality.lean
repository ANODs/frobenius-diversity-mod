/-
  FrobeniusModOptimality.lean
  Standalone Lean 4.36 formalization (zero Mathlib, zero sorry, zero native_decide).

  Formally proves:
    1. Exact Z[sqrt(2)] ring & order arithmetic for 8-PSK squared chord distances.
    2. Global Parity Obstruction Theorem (m = 3): NO 3-permutation 8-PSK code
       (out of all (8!)^3 nonlinear codes) can exceed min_{u != v} D1 D2 D3 = 4.
    3. Global Simplex Euclidean Bound (m = 3): NO 8 points of squared norm 3 in
       F^6 (over any ordered field F, in particular R) can exceed min d_E^2 = 6.
    4. Exact F_8 Frobenius Code Optimality: P8 = (0,2,5,7,3,1,6,4) is conjugate
       to x |-> x^2 on F_8 = F_2[t]/(t^3+t^2+1), matches the 2-XOR hardware map,
       has exact 28-pair spectrum (12x(1,2,3), 12x(1,3,4), 4x(2,2,2)), and
       simultaneously attains BOTH global optima d_prod = 4 and d_E^2 = 6,
       strictly beating Li (2005) optimum LCD (1,1,3) (d_prod = 4 - 2*sqrt(2)).
    5. Group-Theoretic Resonance Theorem: |(Z/2^m Z)* / {+-1}| = 2^(m-2) equals m
       (for m >= 3) if and only if m = 4; and for m = 5 no nontrivial odd multiplier
       mod 32 has order 5 up to sign.
    6. Exact algebraic certificates for m = 4 (resonant P(k)=3k mod 16 and strict
       F_16 Frobenius on F_2[t]/(t^4+t+1)) and m = 5 (F_32 Frobenius on
       F_2[t]/(t^5+t^2+1), including dihedral reflection symmetry x |-> 9 - x mod 32
       and certified strict d_prod separation over ALL proper 32-PSK LCD codes).

  Verified with: /opt/homebrew/bin/lean FrobeniusModOptimality.lean
-/

namespace FrobeniusMod

/-! ## Section 1: Exact Arithmetic in Z[sqrt(2)] -/

structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Add ZSqrt2 := ⟨add⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩

/-- Exact sign predicate for a + b*sqrt(2) > 0 in R (using sqrt(2) irrational). -/
def pos (x : ZSqrt2) : Bool :=
  if x.a > 0 then
    if x.b ≥ 0 then true else decide (x.a * x.a > 2 * x.b * x.b)
  else if x.a == 0 then
    decide (x.b > 0)
  else
    if x.b ≤ 0 then false else decide (2 * x.b * x.b > x.a * x.a)

def gt (x y : ZSqrt2) : Bool := pos (x - y)
def ge (x y : ZSqrt2) : Bool := decide (x == y) || gt x y

end ZSqrt2

/-- Exact squared chord lengths 4*sin^2(d*pi/8) for d in {0,1,2,3,4} in Z[sqrt(2)]. -/
def chord2_8 : Nat → ZSqrt2
  | 0 => ⟨0, 0⟩
  | 1 => ⟨2, -1⟩  -- A = 2 - sqrt(2)
  | 2 => ⟨2, 0⟩   -- B = 2
  | 3 => ⟨2, 1⟩   -- C = 2 + sqrt(2)
  | 4 => ⟨4, 0⟩   -- D = 4
  | _ => ⟨0, 0⟩

def A8 : ZSqrt2 := chord2_8 1
def B8 : ZSqrt2 := chord2_8 2
def C8 : ZSqrt2 := chord2_8 3
def D8 : ZSqrt2 := chord2_8 4

theorem chord_AC_eq_2  : A8 * C8 = ⟨2, 0⟩ := by decide
theorem chord_ABC_eq_4 : A8 * B8 * C8 = ⟨4, 0⟩ := by decide
theorem chord_ACD_eq_8 : A8 * C8 * D8 = ⟨8, 0⟩ := by decide
theorem chord_BBB_eq_8 : B8 * B8 * B8 = ⟨8, 0⟩ := by decide
theorem chord_A2D_lt_4 : ZSqrt2.gt ⟨4, 0⟩ (A8 * A8 * D8) = true := by decide
theorem chord_AB2_lt_4 : ZSqrt2.gt ⟨4, 0⟩ (A8 * B8 * B8) = true := by decide
theorem chord_A2C_lt_4 : ZSqrt2.gt ⟨4, 0⟩ (A8 * A8 * C8) = true := by decide
theorem chord_A2C_val  : A8 * A8 * C8 = ⟨4, -2⟩ := by decide

/-! ## Section 2: Global Parity Obstruction Theorem for m = 3 (All (8!)^3 Codes) -/

/-- Circular index distance on Z/8Z, taking values in {0, 1, 2, 3, 4}. -/
def cdist8 (a b : Fin 8) : Nat :=
  let d1 := (a.val + 8 - b.val) % 8
  let d2 := (b.val + 8 - a.val) % 8
  if d1 ≤ d2 then d1 else d2

def tripleProd8 (d0 d1 d2 : Nat) : ZSqrt2 :=
  chord2_8 d0 * chord2_8 d1 * chord2_8 d2

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Farkas linear certificate: for every (d0,d1,d2) in {1,2,3,4}^3 with
    D(d0)*D(d1)*D(d2) > 4, we have 4*c1 + c2 <= 3 + c4 + odd. -/
theorem farkas_pointwise :
    ∀ d0 d1 d2 : Fin 4,
      let x0 := d0.val + 1
      let x1 := d1.val + 1
      let x2 := d2.val + 1
      ZSqrt2.gt (tripleProd8 x0 x1 x2) ⟨4, 0⟩ = true →
      let c1 := b2n (x0 == 1) + b2n (x1 == 1) + b2n (x2 == 1)
      let c2 := b2n (x0 == 2) + b2n (x1 == 2) + b2n (x2 == 2)
      let c4 := b2n (x0 == 4) + b2n (x1 == 4) + b2n (x2 == 4)
      let odd := b2n ((x0 + x1 + x2) % 2 == 1)
      4 * c1 + c2 ≤ 3 + c4 + odd := by
  decide

/-- Parity of circular distance on Z/8Z equals XOR parity of endpoints. -/
theorem cdist8_parity :
    ∀ a b : Fin 8, cdist8 a b % 2 = (a.val + b.val) % 2 := by
  decide

theorem cdist8_pos_of_ne :
    ∀ a b : Fin 8, a ≠ b → 1 ≤ cdist8 a b ∧ cdist8 a b ≤ 4 := by
  decide

theorem cdist8_eq_zero_iff :
    ∀ a b : Fin 8, cdist8 a b = 0 ↔ a = b := by
  decide

/-- Finite sum over Fin 8. -/
def sumFin8 (g : Fin 8 → Nat) : Nat :=
  g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7

theorem sumFin8_add (g h : Fin 8 → Nat) :
    sumFin8 (fun i => g i + h i) = sumFin8 g + sumFin8 h := by
  dsimp only [sumFin8]; omega

theorem sumFin8_const (c : Nat) : sumFin8 (fun _ => c) = 8 * c := by
  dsimp only [sumFin8]; omega

theorem sumFin8_mul_left (k : Nat) (g : Fin 8 → Nat) :
    sumFin8 (fun i => k * g i) = k * sumFin8 g := by
  dsimp only [sumFin8]
  simp [Nat.mul_add]

theorem sumFin8_le (g h : Fin 8 → Nat) (hle : ∀ i, g i ≤ h i) :
    sumFin8 g ≤ sumFin8 h := by
  dsimp only [sumFin8]
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  have h4 := hle 4; have h5 := hle 5; have h6 := hle 6; have h7 := hle 7
  omega

def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

theorem sumFin8_eq_listSum (g : Fin 8 → Nat) :
    sumFin8 g = (fin8List.map g).foldr (· + ·) 0 := by
  dsimp only [sumFin8, fin8List]
  simp [Nat.add_assoc]

/-- Exact sum invariance under any bijection on Fin 8. -/
private theorem listSum_erase_add [DecidableEq α] (g : α → Nat) :
    ∀ (l : List α) (x : α), x ∈ l →
      (l.map g).foldr (· + ·) 0 = g x + ((l.erase x).map g).foldr (· + ·) 0
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.erase_cons]
    by_cases hxy : (y == x) = true
    · have heq : y = x := eq_of_beq hxy
      subst heq
      simp
    · have hfalse : (y == x) = false := Bool.eq_false_iff.mpr hxy
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.foldr_cons]
      have hne : x ≠ y := fun heq => by subst heq; exact hxy (beq_self_eq_true x)
      have hxys : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      have ih := listSum_erase_add g ys x hxys
      omega

private theorem mem_erase_of_ne [DecidableEq α] {x y : α} {l : List α}
    (hx : x ∈ l) (hne : x ≠ y) : x ∈ l.erase y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.erase_cons]
    by_cases hzy : (z == y) = true
    · have heq : z = y := eq_of_beq hzy
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ hm => exact hm
    · have hfalse : (z == y) = false := Bool.eq_false_iff.mpr hzy
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (ih hm)

private theorem nodup_erase [DecidableEq α] {l : List α} (hnd : l.Nodup) (x : α) :
    (l.erase x).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    simp only [List.erase_cons]
    cases hnd with
    | cons hnot hndzs =>
      by_cases hzx : (z == x) = true
      · simp [hzx]; exact hndzs
      · have hfalse : (z == x) = false := Bool.eq_false_iff.mpr hzx
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine List.nodup_cons.mpr ⟨?_, ih hndzs⟩
        intro hmem
        exact hnot z (List.mem_of_mem_erase hmem) rfl

private theorem not_mem_erase_of_nodup [DecidableEq α] {l : List α} (hnd : l.Nodup) (x : α) :
    x ∉ l.erase x := by
  induction l with
  | nil => intro h; cases h
  | cons z zs ih =>
    cases hnd with
    | cons hnot hndzs =>
      simp only [List.erase_cons]
      by_cases hzx : (z == x) = true
      · have heq : z = x := eq_of_beq hzx
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        intro hmem
        exact hnot z hmem rfl
      · have hfalse : (z == x) = false := Bool.eq_false_iff.mpr hzx
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        intro hmem
        cases hmem with
        | head => exact hzx (beq_self_eq_true x)
        | tail _ hm => exact ih hndzs hm

private theorem foldr_map_perm_eq [DecidableEq α] (g : α → Nat) :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      (l1.map g).foldr (· + ·) 0 = (l2.map g).foldr (· + ·) 0
  | [], l2, _, _, hiff => by
    cases l2 with
    | nil => rfl
    | cons a as =>
      have : a ∈ ([] : List α) := (hiff a).mpr (List.Mem.head as)
      cases this
  | a :: as, l2, hnd1, hnd2, hiff => by
    cases hnd1 with
    | cons hnot hndas =>
      have ha2 : a ∈ l2 := (hiff a).mp (List.Mem.head as)
      rw [List.map_cons, List.foldr_cons, listSum_erase_add g l2 a ha2]
      congr 1
      apply foldr_map_perm_eq g as (l2.erase a) hndas (nodup_erase hnd2 a)
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun heq => by subst heq; exact hnot x hx rfl
        exact mem_erase_of_ne ((hiff x).mp (List.Mem.tail a hx)) hne
      · intro hx
        have hx2 : x ∈ l2 := List.mem_of_mem_erase hx
        have hxa : x ≠ a := fun heq => by
          subst heq; exact not_mem_erase_of_nodup hnd2 x hx
        cases (hiff x).mpr hx2 with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm

theorem sumFin8_bijective (f : Fin 8 → Fin 8)
    (hinj : ∀ x y, f x = f y → x = y) (hsurj : ∀ y, ∃ x, f x = y)
    (g : Fin 8 → Nat) :
    sumFin8 (fun x => g (f x)) = sumFin8 g := by
  rw [sumFin8_eq_listSum, sumFin8_eq_listSum]
  have hmap : (fin8List.map (fun x => g (f x))) = ((fin8List.map f).map g) := by
    simp [List.map_map]
  rw [hmap]
  apply foldr_map_perm_eq g (fin8List.map f) fin8List
  · have hnd0 : fin8List.Nodup := by decide
    have aux : ∀ l : List (Fin 8), l.Nodup → (l.map f).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        cases hl with
        | cons hnot hndas =>
          refine List.nodup_cons.mpr ⟨?_, ih hndas⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
          have : b = a := hinj b a hfb
          exact hnot b hb this.symm
    exact aux fin8List hnd0
  · decide
  · intro y
    have hmem_all : ∀ z : Fin 8, z ∈ fin8List := by decide
    constructor
    · intro _; exact hmem_all y
    · intro _
      rcases hsurj y with ⟨x, hfx⟩
      exact List.mem_map.mpr ⟨x, hmem_all x, hfx⟩

/-- Fixed-point distance counts on Fin 8 for any anchor a. -/
theorem count_dist1_fixed : ∀ a : Fin 8, sumFin8 (fun w => b2n (cdist8 a w == 1)) = 2 := by decide
theorem count_dist2_fixed : ∀ a : Fin 8, sumFin8 (fun w => b2n (cdist8 a w == 2)) = 2 := by decide
theorem count_dist4_fixed : ∀ a : Fin 8, sumFin8 (fun w => b2n (cdist8 a w == 4)) = 1 := by decide

theorem total_dist_count (f : Fin 8 → Fin 8)
    (hinj : ∀ x y, f x = f y → x = y) (hsurj : ∀ y, ∃ x, f x = y) :
    sumFin8 (fun u => sumFin8 (fun v => b2n (cdist8 (f u) (f v) == 1))) = 16 ∧
    sumFin8 (fun u => sumFin8 (fun v => b2n (cdist8 (f u) (f v) == 2))) = 16 ∧
    sumFin8 (fun u => sumFin8 (fun v => b2n (cdist8 (f u) (f v) == 4))) = 8 := by
  have h1 : ∀ u, sumFin8 (fun v => b2n (cdist8 (f u) (f v) == 1)) = 2 := fun u => by
    rw [sumFin8_bijective f hinj hsurj (fun w => b2n (cdist8 (f u) w == 1))]
    exact count_dist1_fixed (f u)
  have h2 : ∀ u, sumFin8 (fun v => b2n (cdist8 (f u) (f v) == 2)) = 2 := fun u => by
    rw [sumFin8_bijective f hinj hsurj (fun w => b2n (cdist8 (f u) w == 2))]
    exact count_dist2_fixed (f u)
  have h4 : ∀ u, sumFin8 (fun v => b2n (cdist8 (f u) (f v) == 4)) = 1 := fun u => by
    rw [sumFin8_bijective f hinj hsurj (fun w => b2n (cdist8 (f u) w == 4))]
    exact count_dist4_fixed (f u)
  refine ⟨?_, ?_, ?_⟩
  · simp [h1, sumFin8_const]
  · simp [h2, sumFin8_const]
  · simp [h4, sumFin8_const]

/-- Bipartite cut upper bound: for any 2-coloring p : Fin 8 -> Bool,
    at most 32 ordered pairs (u, v) have p u != p v. -/
theorem bipartite_cut_le_32 (p : Fin 8 → Bool) :
    sumFin8 (fun u => sumFin8 (fun v => b2n (p u != p v))) ≤ 32 := by
  let k := sumFin8 (fun u => b2n (p u == false))
  have hk_le : k ≤ 8 := by
    have : sumFin8 (fun u => b2n (p u == false)) ≤ sumFin8 (fun _ => 1) :=
      sumFin8_le _ _ (fun u => by cases p u <;> decide)
    rw [sumFin8_const] at this; omega
  have hsum_true : sumFin8 (fun v => b2n (p v == true)) = 8 - k := by
    have hadd : sumFin8 (fun v => b2n (p v == false)) + sumFin8 (fun v => b2n (p v == true)) = 8 := by
      rw [← sumFin8_add]
      have h1 : (fun v => b2n (p v == false) + b2n (p v == true)) = (fun _ => 1) := by
        funext v; cases p v <;> rfl
      rw [h1, sumFin8_const]
    omega
  have hinner : ∀ u, sumFin8 (fun v => b2n (p u != p v)) =
      if p u then k else (8 - k) := by
    intro u
    cases hpu : p u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (fun v => b2n (false != p v)) = (fun v => b2n (p v == true)) := by
        funext v; cases p v <;> rfl
      rw [this, hsum_true]
    · simp only [↓reduceIte]
      have : (fun v => b2n (true != p v)) = (fun v => b2n (p v == false)) := by
        funext v; cases p v <;> rfl
      rw [this]
  have htot : sumFin8 (fun u => sumFin8 (fun v => b2n (p u != p v))) = 2 * (k * (8 - k)) := by
    have hstep : ∀ u, sumFin8 (fun v => b2n (p u != p v)) =
        b2n (p u == true) * k + b2n (p u == false) * (8 - k) := by
      intro u; rw [hinner u]; cases p u <;> simp [b2n]
    have hrew : (fun u => sumFin8 (fun v => b2n (p u != p v))) =
        (fun u => b2n (p u == true) * k + b2n (p u == false) * (8 - k)) := by
      funext u; exact hstep u
    rw [hrew, sumFin8_add]
    have hm1 : sumFin8 (fun u => b2n (p u == true) * k) = k * sumFin8 (fun u => b2n (p u == true)) := by
      rw [← sumFin8_mul_left]
      congr 1; funext u; exact Nat.mul_comm _ _
    have hm2 : sumFin8 (fun u => b2n (p u == false) * (8 - k)) = (8 - k) * k := by
      rw [← sumFin8_mul_left]
      congr 1; funext u; exact Nat.mul_comm _ _
    rw [hm1, hm2, hsum_true, Nat.mul_comm (8 - k) k]
    omega
  rw [htot]
  have hcases : ∀ n : Nat, n ≤ 8 → 2 * (n * (8 - n)) ≤ 32 := by
    intro n hn
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
    | n + 9 => omega
  exact hcases k hk_le

theorem sum_ne_56 : sumFin8 (fun u => sumFin8 (fun v => b2n (u != v))) = 56 := by decide

/-- MAIN THEOREM 1 (m = 3 Global Parity Obstruction):
    For ANY three bijections f0, f1, f2 : Fin 8 -> Fin 8 (covering all (8!)^3
    nonlinear 3-permutation 8-PSK codes), there exists a distinct pair (u, v)
    whose squared product distance D1 * D2 * D3 is NOT strictly greater than 4. -/
theorem m3_parity_obstruction (f0 f1 f2 : Fin 8 → Fin 8)
    (hinj0 : ∀ x y, f0 x = f0 y → x = y) (hsurj0 : ∀ y, ∃ x, f0 x = y)
    (hinj1 : ∀ x y, f1 x = f1 y → x = y) (hsurj1 : ∀ y, ∃ x, f1 x = y)
    (hinj2 : ∀ x y, f2 x = f2 y → x = y) (hsurj2 : ∀ y, ∃ x, f2 x = y) :
    ∃ u v : Fin 8, u ≠ v ∧
      ZSqrt2.gt (tripleProd8 (cdist8 (f0 u) (f0 v))
                             (cdist8 (f1 u) (f1 v))
                             (cdist8 (f2 u) (f2 v))) ⟨4, 0⟩ = false := by
  refine Classical.byContradiction fun hnone => ?_
  have hall : ∀ u v : Fin 8, u ≠ v →
      ZSqrt2.gt (tripleProd8 (cdist8 (f0 u) (f0 v))
                             (cdist8 (f1 u) (f1 v))
                             (cdist8 (f2 u) (f2 v))) ⟨4, 0⟩ = true := by
    intro u v hne
    cases hgt : ZSqrt2.gt (tripleProd8 (cdist8 (f0 u) (f0 v))
                                       (cdist8 (f1 u) (f1 v))
                                       (cdist8 (f2 u) (f2 v))) ⟨4, 0⟩
    · exfalso; exact hnone ⟨u, v, hne, hgt⟩
    · rfl
  let c1 (u v : Fin 8) :=
    b2n (cdist8 (f0 u) (f0 v) == 1) + b2n (cdist8 (f1 u) (f1 v) == 1) + b2n (cdist8 (f2 u) (f2 v) == 1)
  let c2 (u v : Fin 8) :=
    b2n (cdist8 (f0 u) (f0 v) == 2) + b2n (cdist8 (f1 u) (f1 v) == 2) + b2n (cdist8 (f2 u) (f2 v) == 2)
  let c4 (u v : Fin 8) :=
    b2n (cdist8 (f0 u) (f0 v) == 4) + b2n (cdist8 (f1 u) (f1 v) == 4) + b2n (cdist8 (f2 u) (f2 v) == 4)
  let par (u : Fin 8) : Bool := ((f0 u).val + (f1 u).val + (f2 u).val) % 2 == 1
  let odd (u v : Fin 8) := b2n (par u != par v)

  have hpt : ∀ u v : Fin 8, 4 * c1 u v + c2 u v ≤ 3 * b2n (u != v) + c4 u v + odd u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have h0 : cdist8 (f0 u) (f0 u) = 0 := (cdist8_eq_zero_iff _ _).mpr rfl
      have h1 : cdist8 (f1 u) (f1 u) = 0 := (cdist8_eq_zero_iff _ _).mpr rfl
      have h2 : cdist8 (f2 u) (f2 u) = 0 := (cdist8_eq_zero_iff _ _).mpr rfl
      simp [c1, c2, c4, odd, h0, h1, h2, b2n]
    · have hne_b : b2n (u != v) = 1 := by
        have : (u != v) = true := bne_iff_ne.mpr huv
        simp [this, b2n]
      have hd0 := cdist8_pos_of_ne (f0 u) (f0 v) (fun h => huv (hinj0 _ _ h))
      have hd1 := cdist8_pos_of_ne (f1 u) (f1 v) (fun h => huv (hinj1 _ _ h))
      have hd2 := cdist8_pos_of_ne (f2 u) (f2 v) (fun h => huv (hinj2 _ _ h))
      let i0 : Fin 4 := ⟨cdist8 (f0 u) (f0 v) - 1, by omega⟩
      let i1 : Fin 4 := ⟨cdist8 (f1 u) (f1 v) - 1, by omega⟩
      let i2 : Fin 4 := ⟨cdist8 (f2 u) (f2 v) - 1, by omega⟩
      have he0 : i0.val + 1 = cdist8 (f0 u) (f0 v) := by show cdist8 (f0 u) (f0 v) - 1 + 1 = _; omega
      have he1 : i1.val + 1 = cdist8 (f1 u) (f1 v) := by show cdist8 (f1 u) (f1 v) - 1 + 1 = _; omega
      have he2 : i2.val + 1 = cdist8 (f2 u) (f2 v) := by show cdist8 (f2 u) (f2 v) - 1 + 1 = _; omega
      have hfark := farkas_pointwise i0 i1 i2 (by rw [he0, he1, he2]; exact hall u v huv)
      rw [he0, he1, he2] at hfark
      have hodd_eq : b2n ((cdist8 (f0 u) (f0 v) + cdist8 (f1 u) (f1 v) + cdist8 (f2 u) (f2 v)) % 2 == 1) = odd u v := by
        have hp0 := cdist8_parity (f0 u) (f0 v)
        have hp1 := cdist8_parity (f1 u) (f1 v)
        have hp2 := cdist8_parity (f2 u) (f2 v)
        have hmod : (cdist8 (f0 u) (f0 v) + cdist8 (f1 u) (f1 v) + cdist8 (f2 u) (f2 v)) % 2 =
            (((f0 u).val + (f1 u).val + (f2 u).val) % 2 + ((f0 v).val + (f1 v).val + (f2 v).val) % 2) % 2 := by
          omega
        simp only [odd, par, hmod]
        have hu2 : ((f0 u).val + (f1 u).val + (f2 u).val) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hv2 : ((f0 v).val + (f1 v).val + (f2 v).val) % 2 < 2 := Nat.mod_lt _ (by decide)
        generalize ((f0 u).val + (f1 u).val + (f2 u).val) % 2 = a at hu2 ⊢
        generalize ((f0 v).val + (f1 v).val + (f2 v).val) % 2 = b at hv2 ⊢
        match a, b with
        | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide
        | _ + 2, _ | _, _ + 2 => omega
      rw [hne_b]
      simp only [c1, c2, c4] at ⊢
      rw [hodd_eq] at hfark
      omega

  have hsum_le :
      sumFin8 (fun u => sumFin8 (fun v => 4 * c1 u v + c2 u v)) ≤
      sumFin8 (fun u => sumFin8 (fun v => 3 * b2n (u != v) + c4 u v + odd u v)) :=
    sumFin8_le _ _ (fun u => sumFin8_le _ _ (fun v => hpt u v))

  rcases total_dist_count f0 hinj0 hsurj0 with ⟨h0_1, h0_2, h0_4⟩
  rcases total_dist_count f1 hinj1 hsurj1 with ⟨h1_1, h1_2, h1_4⟩
  rcases total_dist_count f2 hinj2 hsurj2 with ⟨h2_1, h2_2, h2_4⟩

  have hS1 : sumFin8 (fun u => sumFin8 (fun v => c1 u v)) = 48 := by
    simp only [c1, sumFin8_add]; omega
  have hS2 : sumFin8 (fun u => sumFin8 (fun v => c2 u v)) = 48 := by
    simp only [c2, sumFin8_add]; omega
  have hS4 : sumFin8 (fun u => sumFin8 (fun v => c4 u v)) = 24 := by
    simp only [c4, sumFin8_add]; omega
  have hSodd : sumFin8 (fun u => sumFin8 (fun v => odd u v)) ≤ 32 :=
    bipartite_cut_le_32 par

  have hLHS : sumFin8 (fun u => sumFin8 (fun v => 4 * c1 u v + c2 u v)) = 240 := by
    simp only [sumFin8_add, sumFin8_mul_left, hS1, hS2]
  have hRHS : sumFin8 (fun u => sumFin8 (fun v => 3 * b2n (u != v) + c4 u v + odd u v)) =
      168 + 24 + sumFin8 (fun u => sumFin8 (fun v => odd u v)) := by
    simp only [sumFin8_add, sumFin8_mul_left, sum_ne_56, hS4]
  omega

/-! ## Section 3: Global Simplex Euclidean Bound (m = 3, d_E^2 <= 6 in F^6) -/

/-- Minimal ordered field axiomatization (satisfied by R and Q). -/
class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  lt : F → F → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

section SimplexBound
variable {F : Type} [OF : OrderedField F]

local notation "𝟘" => OrderedField.zero (F := F)
local notation "𝟙" => OrderedField.one (F := F)
local infixl:65 " ⊞ " => OrderedField.add
local prefix:75 "⊖" => OrderedField.neg
local infixl:70 " ⊠ " => OrderedField.mul
local infix:50 " ≺ " => OrderedField.lt

private def subF (a b : F) : F := a ⊞ (⊖b)
private def leF (a b : F) : Prop := a ≺ b ∨ a = b
private def twoF : F := 𝟙 ⊞ 𝟙
private def threeF : F := twoF ⊞ 𝟙
private def sixF : F := threeF ⊞ threeF

private theorem add_zeroF (a : F) : a ⊞ 𝟘 = a := by
  rw [OF.add_comm, OF.zero_add]
private theorem neg_addF (a : F) : (⊖a) ⊞ a = 𝟘 := by
  rw [OF.add_comm, OF.add_neg]
private theorem right_distribF (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [OF.mul_comm, OF.left_distrib, OF.mul_comm c a, OF.mul_comm c b]
private theorem mul_zeroF (a : F) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← OF.left_distrib, OF.zero_add, add_zeroF]
  have h2 := congrArg (fun x => (⊖(a ⊠ 𝟘)) ⊞ x) h
  rw [← OF.add_assoc, ← OF.add_assoc, neg_addF, OF.zero_add, OF.zero_add] at h2
  exact h2
private theorem zero_mulF (a : F) : 𝟘 ⊠ a = 𝟘 := by
  rw [OF.mul_comm, mul_zeroF]
private theorem mul_negF (a b : F) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  have h : (a ⊠ b) ⊞ (a ⊠ (⊖b)) = 𝟘 := by
    rw [← OF.left_distrib, OF.add_neg, mul_zeroF]
  have h2 := congrArg (fun x => (⊖(a ⊠ b)) ⊞ x) h
  rw [← OF.add_assoc, neg_addF, OF.zero_add, add_zeroF] at h2
  exact h2
private theorem neg_mulF (a b : F) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  rw [OF.mul_comm, mul_negF, OF.mul_comm]
private theorem neg_negF (a : F) : ⊖(⊖a) = a := by
  have h : (⊖a) ⊞ (⊖(⊖a)) = (⊖a) ⊞ a := by rw [OF.add_neg, neg_addF]
  have h2 := congrArg (fun x => a ⊞ x) h
  rw [← OF.add_assoc, ← OF.add_assoc, OF.add_neg, OF.zero_add, OF.zero_add] at h2
  exact h2
private theorem neg_zeroF : (⊖(𝟘 : F)) = 𝟘 := by
  have h := OF.add_neg (𝟘 : F); rw [OF.zero_add] at h; exact h
private theorem neg_add_distF (a b : F) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  have h : (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b)) = 𝟘 := by
    rw [OF.add_assoc, ← OF.add_assoc b (⊖a), OF.add_comm b (⊖a), OF.add_assoc (⊖a) b (⊖b),
        OF.add_neg, add_zeroF, OF.add_neg]
  have h2 := congrArg (fun x => (⊖(a ⊞ b)) ⊞ x) h
  rw [← OF.add_assoc, neg_addF, OF.zero_add, add_zeroF] at h2
  exact h2.symm
private theorem lt_neg_of_pos (a : F) (h : 𝟘 ≺ a) : (⊖a) ≺ 𝟘 := by
  have h1 := OF.add_lt_add_left 𝟘 a (⊖a) h
  rw [add_zeroF, neg_addF] at h1; exact h1
private theorem pos_neg_of_lt (a : F) (h : a ≺ 𝟘) : 𝟘 ≺ (⊖a) := by
  have h1 := OF.add_lt_add_left a 𝟘 (⊖a) h
  rw [neg_addF, add_zeroF] at h1; exact h1
private theorem add_lt_addF {a b c d : F} (h1 : a ≺ b) (h2 : c ≺ d) : (a ⊞ c) ≺ (b ⊞ d) := by
  have p1 : (a ⊞ c) ≺ (a ⊞ d) := OF.add_lt_add_left c d a h2
  have p2 : (a ⊞ d) ≺ (b ⊞ d) := by
    rw [OF.add_comm a d, OF.add_comm b d]; exact OF.add_lt_add_left a b d h1
  exact OF.lt_trans _ _ _ p1 p2
private theorem add_le_addF {a b c d : F} (h1 : leF a b) (h2 : leF c d) : leF (a ⊞ c) (b ⊞ d) := by
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
  · exact Or.inl (add_lt_addF h1 h2)
  · exact Or.inl (by rw [OF.add_comm a c, OF.add_comm b c]; exact OF.add_lt_add_left a b c h1)
  · exact Or.inl (OF.add_lt_add_left c d a h2)
  · exact Or.inr rfl
private theorem add_lt_leF {a b c d : F} (h1 : a ≺ b) (h2 : leF c d) : (a ⊞ c) ≺ (b ⊞ d) := by
  rcases h2 with h2 | rfl
  · exact add_lt_addF h1 h2
  · rw [OF.add_comm a c, OF.add_comm b c]; exact OF.add_lt_add_left a b c h1
private theorem sq_nonnegF (a : F) : leF 𝟘 (a ⊠ a) := by
  rcases OF.lt_trichotomy 𝟘 a with h | h | h
  · exact Or.inl (OF.mul_pos a a h h)
  · subst h; rw [mul_zeroF]; exact Or.inr rfl
  · have hn : 𝟘 ≺ (⊖a) := pos_neg_of_lt a h
    have hp := OF.mul_pos (⊖a) (⊖a) hn hn
    rw [neg_mulF, mul_negF, neg_negF] at hp
    exact Or.inl hp
private theorem mul_neg_of_pos_neg {a b : F} (ha : 𝟘 ≺ a) (hb : b ≺ 𝟘) : (a ⊠ b) ≺ 𝟘 := by
  have hp := OF.mul_pos a (⊖b) ha (pos_neg_of_lt b hb)
  rw [mul_negF] at hp
  have h1 := lt_neg_of_pos _ hp
  rw [neg_negF] at h1; exact h1
private theorem mul_le_zero_of_nonneg_neg {a b : F} (ha : leF 𝟘 a) (hb : b ≺ 𝟘) : leF (a ⊠ b) 𝟘 := by
  rcases ha with ha | rfl
  · exact Or.inl (mul_neg_of_pos_neg ha hb)
  · rw [zero_mulF]; exact Or.inr rfl
private theorem le_of_not_lt {a b : F} (h : ¬ b ≺ a) : leF a b := by
  rcases OF.lt_trichotomy a b with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd h3 h
private theorem not_lt_of_le {a b : F} (h : leF a b) : ¬ b ≺ a := by
  rcases h with h | rfl
  · intro hba; exact OF.lt_irrefl a (OF.lt_trans a b a h hba)
  · exact OF.lt_irrefl a

/-- Finite sum over Fin n in an OrderedField. -/
def fsum {n : Nat} (g : Fin n → F) : F :=
  match n with
  | 0 => 𝟘
  | _ + 1 => fsum (fun i => g i.castSucc) ⊞ g (Fin.last _)

private theorem fsum_succ {n : Nat} (g : Fin (n + 1) → F) :
    fsum g = fsum (fun i : Fin n => g i.castSucc) ⊞ g (Fin.last n) := rfl

private theorem fsum_zero {n : Nat} : fsum (n := n) (fun _ => (𝟘 : F)) = 𝟘 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [fsum, ih, OF.zero_add]

private theorem fsum_add {n : Nat} (g h : Fin n → F) :
    fsum (fun i => g i ⊞ h i) = fsum g ⊞ fsum h := by
  induction n with
  | zero => simp [fsum, OF.zero_add]
  | succ k ih =>
    simp only [fsum, ih]
    rw [OF.add_assoc, OF.add_assoc, ← OF.add_assoc (fsum (fun i : Fin k => h i.castSucc)),
        OF.add_comm (fsum (fun i : Fin k => h i.castSucc)) (g (Fin.last k)), OF.add_assoc]

private theorem fsum_mul_left {n : Nat} (c : F) (g : Fin n → F) :
    fsum (fun i => c ⊠ g i) = c ⊠ fsum g := by
  induction n with
  | zero => simp [fsum, mul_zeroF]
  | succ k ih => simp [fsum, ih, OF.left_distrib]

private theorem fsum_mul_right {n : Nat} (g : Fin n → F) (c : F) :
    fsum (fun i => g i ⊠ c) = fsum g ⊠ c := by
  induction n with
  | zero => simp [fsum, zero_mulF]
  | succ k ih => simp [fsum, ih, right_distribF]

private theorem fsum_neg {n : Nat} (g : Fin n → F) :
    fsum (fun i => ⊖(g i)) = ⊖(fsum g) := by
  induction n with
  | zero => simp [fsum, neg_zeroF]
  | succ k ih => simp [fsum, ih, neg_add_distF]

private theorem fsum_nonneg {n : Nat} (g : Fin n → F) (h : ∀ i, leF 𝟘 (g i)) :
    leF 𝟘 (fsum g) := by
  induction n with
  | zero => exact Or.inr rfl
  | succ k ih =>
    simp only [fsum]
    have h1 := ih (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    have h3 := add_le_addF h1 h2
    rw [OF.zero_add] at h3; exact h3

private theorem fsum_neg_of_exists_lt {n : Nat} (g : Fin n → F)
    (hle : ∀ i, leF (g i) 𝟘) (hex : ∃ i, g i ≺ 𝟘) : fsum g ≺ 𝟘 := by
  induction n with
  | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    simp only [fsum]
    rcases hex with ⟨i, hi⟩
    by_cases hlast : i = Fin.last k
    · subst hlast
      have h1 : leF (fsum (fun j : Fin k => g j.castSucc)) 𝟘 := by
        have hpos : leF 𝟘 (fsum (fun j : Fin k => ⊖(g j.castSucc))) :=
          fsum_nonneg _ (fun j => by
            rcases hle j.castSucc with hj | hj
            · exact Or.inl (pos_neg_of_lt _ hj)
            · rw [hj, neg_zeroF]; exact Or.inr rfl)
        rw [fsum_neg] at hpos
        rcases hpos with hp | hp
        · have := lt_neg_of_pos _ hp; rw [neg_negF] at this; exact Or.inl this
        · have : ⊖(⊖(fsum (fun j : Fin k => g j.castSucc))) = ⊖(𝟘 : F) := congrArg OF.neg hp.symm
          rw [neg_negF, neg_zeroF] at this; exact Or.inr this
      have h2 := add_lt_leF hi h1
      rw [OF.add_comm, OF.zero_add] at h2; exact h2
    · have hlt : i.val < k := by
        have := i.isLt
        have hne : i.val ≠ k := fun heq => hlast (Fin.ext heq)
        omega
      let i' : Fin k := ⟨i.val, hlt⟩
      have hi' : g i'.castSucc ≺ 𝟘 := by
        have : i'.castSucc = i := Fin.ext rfl
        rw [this]; exact hi
      have h1 := ih (fun j => g j.castSucc) (fun j => hle j.castSucc) ⟨i', hi'⟩
      have h2 := add_lt_leF h1 (hle (Fin.last k))
      rw [OF.zero_add] at h2; exact h2

private theorem fsum_comm {m n : Nat} (g : Fin m → Fin n → F) :
    fsum (fun i => fsum (fun j => g i j)) = fsum (fun j => fsum (fun i => g i j)) := by
  induction m with
  | zero => simp [fsum, fsum_zero]
  | succ k ih =>
    simp only [fsum, ih]
    rw [← fsum_add]

/-- Gaussian elimination: any n-by-m homogeneous linear system with n < m has a
    nontrivial solution c : Fin m -> F over any OrderedField. -/
theorem linear_dep :
    ∀ (n m : Nat), n < m → ∀ (A : Fin n → Fin m → F),
      ∃ c : Fin m → F, (∃ i, c i ≠ 𝟘) ∧ ∀ r : Fin n, fsum (fun i => A r i ⊠ c i) = 𝟘 := by
  intro n
  induction n with
  | zero =>
    intro m hm A
    refine ⟨fun _ => 𝟙, ⟨⟨0, hm⟩, OF.zero_ne_one.symm⟩, fun r => Fin.elim0 r⟩
  | succ n' ih =>
    intro m hm A
    by_cases hzero : ∀ i : Fin m, A (Fin.last n') i = 𝟘
    · have hm' : n' < m := by omega
      rcases ih m hm' (fun r i => A r.castSucc i) with ⟨c, hne, hsol⟩
      refine ⟨c, hne, fun r => ?_⟩
      by_cases hrl : r = Fin.last n'
      · subst hrl
        have : (fun i => A (Fin.last n') i ⊠ c i) = (fun _ => 𝟘) := by
          funext i; rw [hzero i, zero_mulF]
        rw [this, fsum_zero]
      · have hlt : r.val < n' := by
          have := r.isLt
          have : r.val ≠ n' := fun h => hrl (Fin.ext h)
          omega
        let r' : Fin n' := ⟨r.val, hlt⟩
        have hr' : r'.castSucc = r := Fin.ext rfl
        rw [← hr']; exact hsol r'
    · have hex : ∃ p : Fin m, A (Fin.last n') p ≠ 𝟘 :=
        Classical.byContradiction fun hall =>
          hzero (fun i => Classical.byContradiction fun h => hall ⟨i, h⟩)
      rcases hex with ⟨p, hp⟩
      cases m with
      | zero => omega
      | succ m' =>
        let embed (j : Fin m') : Fin (m' + 1) :=
          if j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
        let invP := OF.inv (A (Fin.last n') p)
        let B (r : Fin n') (j : Fin m') : F :=
          A r.castSucc (embed j) ⊞ (⊖((A r.castSucc p ⊠ invP) ⊠ A (Fin.last n') (embed j)))
        rcases ih m' (by omega) B with ⟨d, ⟨j0, hj0⟩, hdsol⟩
        let cp : F := ⊖(invP ⊠ fsum (fun j : Fin m' => A (Fin.last n') (embed j) ⊠ d j))
        let c (i : Fin (m' + 1)) : F :=
          if hlt : i.val < p.val then d ⟨i.val, by omega⟩
          else if heq : i.val = p.val then cp
          else d ⟨i.val - 1, by omega⟩
        have hc_p : c p = cp := by
          dsimp only [c]
          simp [Nat.lt_irrefl]
        have hc_emb : ∀ j : Fin m', c (embed j) = d j := by
          intro j; dsimp only [c, embed]
          split
          · simp
          · rename_i hge
            have h1 : ¬ (j.val + 1 < p.val) := by omega
            have h2 : ¬ (j.val + 1 = p.val) := by omega
            simp [h1, h2]
        have hsplit : ∀ (g : Fin (m' + 1) → F),
            fsum g = g p ⊞ fsum (fun j : Fin m' => g (embed j)) := by
          intro g
          have aux : ∀ (k : Nat) (q : Fin (k + 1)) (h : Fin (k + 1) → F),
              fsum h = h q ⊞ fsum (fun j : Fin k =>
                h (if j.val < q.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)) := by
            intro k
            induction k with
            | zero =>
              intro q h
              have hq : q = ⟨0, by decide⟩ := Fin.ext (by omega)
              subst hq
              simp [fsum, OF.zero_add, add_zeroF]
            | succ k' ihk =>
              intro q h
              by_cases hql : q.val = k' + 1
              · have hqeq : q = Fin.last (k' + 1) := Fin.ext hql
                subst hqeq
                rw [fsum_succ h, OF.add_comm]
                congr 1
                congr 1; funext j
                have hj : j.val < k' + 1 := j.isLt
                have hfin : (if j.val < (Fin.last (k' + 1)).val
                    then (⟨j.val, by omega⟩ : Fin (k' + 2))
                    else ⟨j.val + 1, by omega⟩) = j.castSucc := by
                  simp only [Fin.last, hj, ↓reduceIte]; exact Fin.ext rfl
                rw [hfin]
              · have hqlt : q.val < k' + 1 := by omega
                let q' : Fin (k' + 1) := ⟨q.val, hqlt⟩
                have hrec := ihk q' (fun j => h j.castSucc)
                rw [fsum_succ h, hrec, OF.add_assoc, fsum_succ]
                have hq_eq : h q'.castSucc = h q := congrArg h (Fin.ext rfl)
                have hlast_emb : (if (Fin.last k').val < q.val
                    then (⟨(Fin.last k').val, by omega⟩ : Fin (k' + 2))
                    else ⟨(Fin.last k').val + 1, by omega⟩) = Fin.last (k' + 1) := by
                  have : ¬ k' < q.val := by omega
                  simp only [Fin.last] at this ⊢
                  split
                  · omega
                  · rfl
                have hsum_eq : (fsum fun j : Fin k' =>
                      h (if j.val < q'.val then (⟨j.val, by omega⟩ : Fin (k' + 1)) else ⟨j.val + 1, by omega⟩).castSucc) =
                    (fsum fun j : Fin k' =>
                      h (if j.castSucc.val < q.val then (⟨j.castSucc.val, by omega⟩ : Fin (k' + 2)) else ⟨j.castSucc.val + 1, by omega⟩)) := by
                  congr 1; funext j
                  by_cases hc : j.val < q.val
                  · have h1 : (if j.val < q'.val then (⟨j.val, by omega⟩ : Fin (k' + 1)) else ⟨j.val + 1, by omega⟩).castSucc =
                        (if j.castSucc.val < q.val then (⟨j.castSucc.val, by omega⟩ : Fin (k' + 2)) else ⟨j.castSucc.val + 1, by omega⟩) := by
                      apply Fin.ext; simp [q', hc]
                    rw [h1]
                  · have h2 : (if j.val < q'.val then (⟨j.val, by omega⟩ : Fin (k' + 1)) else ⟨j.val + 1, by omega⟩).castSucc =
                        (if j.castSucc.val < q.val then (⟨j.castSucc.val, by omega⟩ : Fin (k' + 2)) else ⟨j.castSucc.val + 1, by omega⟩) := by
                      apply Fin.ext; simp [q', hc]
                    rw [h2]
                rw [hq_eq, hlast_emb, hsum_eq]
          exact aux m' p g
        refine ⟨c, ⟨embed j0, by rw [hc_emb]; exact hj0⟩, fun r => ?_⟩
        rw [hsplit (fun i => A r i ⊠ c i), hc_p]
        have hrew : (fun j : Fin m' => A r (embed j) ⊠ c (embed j)) =
            (fun j : Fin m' => A r (embed j) ⊠ d j) := by
          funext j; rw [hc_emb j]
        rw [hrew]
        by_cases hrl : r = Fin.last n'
        · subst hrl
          rw [mul_negF, ← OF.mul_assoc, OF.mul_inv _ hp, OF.one_mul, neg_addF]
        · have hlt : r.val < n' := by
            have := r.isLt
            have : r.val ≠ n' := fun h => hrl (Fin.ext h)
            omega
          let r' : Fin n' := ⟨r.val, hlt⟩
          have hr' : r'.castSucc = r := Fin.ext rfl
          rw [← hr']
          have hB0 := hdsol r'
          have hBexp : fsum (fun j : Fin m' => B r' j ⊠ d j) =
              fsum (fun j : Fin m' => A r'.castSucc (embed j) ⊠ d j) ⊞
              (⊖((A r'.castSucc p ⊠ invP) ⊠ fsum (fun j : Fin m' => A (Fin.last n') (embed j) ⊠ d j))) := by
            have hfn : (fun j : Fin m' => B r' j ⊠ d j) =
                (fun j : Fin m' => (A r'.castSucc (embed j) ⊠ d j) ⊞
                  (⊖((A r'.castSucc p ⊠ invP) ⊠ (A (Fin.last n') (embed j) ⊠ d j)))) := by
              funext j; dsimp [B]
              rw [right_distribF, neg_mulF, OF.mul_assoc]
            rw [hfn, fsum_add, fsum_neg, fsum_mul_left]
          rw [hBexp] at hB0
          rw [mul_negF, ← OF.mul_assoc, OF.add_comm]
          exact hB0

/-- Inner product in F^6. -/
def dot6 (x y : Fin 6 → F) : F := fsum (fun j => x j ⊠ y j)

/-- MAIN THEOREM 2 (m = 3 Global Simplex Euclidean Bound):
    For ANY 8 points v_0, ..., v_7 in F^6 (for any OrderedField F, e.g. R)
    all lying on the sphere of squared radius 3, there exist u != w with
    ||v_u - v_w||^2 <= 6. -/
theorem m3_simplex_bound (v : Fin 8 → Fin 6 → F)
    (hnorm : ∀ u : Fin 8, dot6 (v u) (v u) = threeF) :
    ∃ u w : Fin 8, u ≠ w ∧ leF (dot6 (fun j => subF (v u j) (v w j))
                                      (fun j => subF (v u j) (v w j))) sixF := by
  refine Classical.byContradiction fun hnone => ?_
  have hneg_dot : ∀ u w : Fin 8, u ≠ w → dot6 (v u) (v w) ≺ 𝟘 := by
    intro u w hne
    have hgt6 : sixF ≺ dot6 (fun j => subF (v u j) (v w j)) (fun j => subF (v u j) (v w j)) :=
      Classical.byContradiction fun hle => hnone ⟨u, w, hne, le_of_not_lt hle⟩
    have hexp : dot6 (fun j => subF (v u j) (v w j)) (fun j => subF (v u j) (v w j)) =
        sixF ⊞ (⊖(twoF ⊠ dot6 (v u) (v w))) := by
      unfold dot6 subF
      have hterm : (fun j : Fin 6 => (v u j ⊞ (⊖(v w j))) ⊠ (v u j ⊞ (⊖(v w j)))) =
          (fun j : Fin 6 => ((v u j ⊠ v u j) ⊞ (v w j ⊠ v w j)) ⊞ (⊖(twoF ⊠ (v u j ⊠ v w j)))) := by
        funext j
        rw [right_distribF, OF.left_distrib, OF.left_distrib, mul_negF, neg_mulF, mul_negF, neg_mulF, neg_negF]
        have h2 : twoF ⊠ (v u j ⊠ v w j) = (v u j ⊠ v w j) ⊞ (v u j ⊠ v w j) := by
          unfold twoF; rw [right_distribF, OF.one_mul]
        rw [h2, neg_add_distF, OF.mul_comm (v w j) (v u j)]
        rw [OF.add_assoc, ← OF.add_assoc (⊖(v u j ⊠ v w j)) (⊖(v u j ⊠ v w j)) (v w j ⊠ v w j),
            OF.add_comm ((⊖(v u j ⊠ v w j)) ⊞ (⊖(v u j ⊠ v w j))) (v w j ⊠ v w j),
            ← OF.add_assoc]
      rw [hterm, fsum_add, fsum_add, fsum_neg, fsum_mul_left]
      have hu := hnorm u; have hw := hnorm w
      unfold dot6 at hu hw
      rw [hu, hw]; rfl
    rw [hexp] at hgt6
    have h0 : 𝟘 ≺ ⊖(twoF ⊠ dot6 (v u) (v w)) := by
      have h1 := OF.add_lt_add_left sixF (sixF ⊞ (⊖(twoF ⊠ dot6 (v u) (v w)))) (⊖sixF) hgt6
      rw [neg_addF, ← OF.add_assoc, neg_addF, OF.zero_add] at h1; exact h1
    have h2lt : (twoF ⊠ dot6 (v u) (v w)) ≺ 𝟘 := by
      have h1 := lt_neg_of_pos _ h0; rw [neg_negF] at h1; exact h1
    rcases OF.lt_trichotomy (dot6 (v u) (v w)) 𝟘 with hlt | heq | hgt
    · exact hlt
    · rw [heq, mul_zeroF] at h2lt; exact absurd h2lt (OF.lt_irrefl 𝟘)
    · exfalso
      have h1pos : (𝟘 : F) ≺ 𝟙 := by
        rcases OF.lt_trichotomy 𝟘 𝟙 with h | h | h
        · exact h
        · exact absurd h OF.zero_ne_one
        · have hn := pos_neg_of_lt 𝟙 h
          have hp := OF.mul_pos (⊖𝟙) (⊖𝟙) hn hn
          rw [neg_mulF, mul_negF, neg_negF, OF.one_mul] at hp; exact hp
      have h2pos : (𝟘 : F) ≺ twoF := by
        unfold twoF
        have := add_lt_addF h1pos h1pos; rw [OF.zero_add] at this; exact this
      have hprod := OF.mul_pos twoF (dot6 (v u) (v w)) h2pos hgt
      exact OF.lt_irrefl 𝟘 (OF.lt_trans 𝟘 _ 𝟘 hprod h2lt)

  let A (r : Fin 7) (i : Fin 8) : F :=
    if h0 : r.val = 0 then 𝟙 else v i ⟨r.val - 1, by omega⟩
  rcases linear_dep 7 8 (by decide) A with ⟨c, ⟨i0, hi0⟩, hsol⟩
  have hsum_c : fsum c = 𝟘 := by
    have h0 := hsol ⟨0, by decide⟩
    have hfn : (fun i => A ⟨0, by decide⟩ i ⊠ c i) = c := by
      funext i; dsimp [A]; rw [OF.one_mul]
    rw [hfn] at h0; exact h0
  have hsum_cv : ∀ j : Fin 6, fsum (fun i => c i ⊠ v i j) = 𝟘 := by
    intro j
    have hr := hsol ⟨j.val + 1, by omega⟩
    have hfn : (fun i => A ⟨j.val + 1, by omega⟩ i ⊠ c i) = (fun i => c i ⊠ v i j) := by
      funext i; dsimp [A]; rw [OF.mul_comm]
    rw [hfn] at hr; exact hr

  have hdec : ∀ i : Fin 8, ∃ p q : F,
      leF 𝟘 p ∧ leF 𝟘 q ∧ (p = 𝟘 ∨ q = 𝟘) ∧ (p ⊞ (⊖q) = c i) := by
    intro i
    rcases OF.lt_trichotomy 𝟘 (c i) with h | h | h
    · exact ⟨c i, 𝟘, Or.inl h, Or.inr rfl, Or.inr rfl, by rw [neg_zeroF, add_zeroF]⟩
    · exact ⟨𝟘, 𝟘, Or.inr rfl, Or.inr rfl, Or.inl rfl, by rw [neg_zeroF, OF.zero_add, h]⟩
    · exact ⟨𝟘, ⊖(c i), Or.inr rfl, Or.inl (pos_neg_of_lt _ h), Or.inl rfl,
             by rw [OF.zero_add, neg_negF]⟩
  let p (i : Fin 8) : F := Classical.choose (hdec i)
  let q (i : Fin 8) : F := Classical.choose (Classical.choose_spec (hdec i))
  have hpq : ∀ i, leF 𝟘 (p i) ∧ leF 𝟘 (q i) ∧ (p i = 𝟘 ∨ q i = 𝟘) ∧ (p i ⊞ (⊖(q i)) = c i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hdec i))

  have hp_eq_q : fsum p = fsum q := by
    have h0 : fsum p ⊞ (⊖(fsum q)) = 𝟘 := by
      rw [← fsum_neg, ← fsum_add]
      have : (fun i => p i ⊞ (⊖(q i))) = c := by funext i; exact (hpq i).2.2.2
      rw [this, hsum_c]
    have h1 := congrArg (fun x => x ⊞ fsum q) h0
    rw [OF.add_assoc, neg_addF, add_zeroF, OF.zero_add] at h1; exact h1
  have hex_pos_p : ∃ ip : Fin 8, 𝟘 ≺ p ip :=
    Classical.byContradiction fun hall => by
      have hp0 : ∀ i, p i = 𝟘 := fun i => by
        rcases (hpq i).1 with h | h
        · exact absurd ⟨i, h⟩ hall
        · exact h.symm
      have hfp : fsum p = 𝟘 := by
        have : p = (fun _ => 𝟘) := funext hp0; rw [this, fsum_zero]
      have hfq : fsum q = 𝟘 := by rw [← hp_eq_q, hfp]
      have hq0 : ∀ i, q i = 𝟘 := by
        intro i
        rcases (hpq i).2.1 with hqlt | hqeq
        · exfalso
          have hlt : fsum (fun k => ⊖(q k)) ≺ 𝟘 :=
            fsum_neg_of_exists_lt _
              (fun k => by
                rcases (hpq k).2.1 with h | h
                · exact Or.inl (lt_neg_of_pos _ h)
                · rw [← h, neg_zeroF]; exact Or.inr rfl)
              ⟨i, lt_neg_of_pos _ hqlt⟩
          rw [fsum_neg, hfq, neg_zeroF] at hlt
          exact OF.lt_irrefl 𝟘 hlt
        · exact hqeq.symm
      have hc0 : c i0 = 𝟘 := by
        have := (hpq i0).2.2.2; rw [hp0 i0, hq0 i0, neg_zeroF, OF.zero_add] at this; exact this.symm
      exact hi0 hc0
  have hex_pos_q : ∃ iq : Fin 8, 𝟘 ≺ q iq :=
    Classical.byContradiction fun hall => by
      have hq0 : ∀ i, q i = 𝟘 := fun i => by
        rcases (hpq i).2.1 with h | h
        · exact absurd ⟨i, h⟩ hall
        · exact h.symm
      have hfq : fsum q = 𝟘 := by
        have : q = (fun _ => 𝟘) := funext hq0; rw [this, fsum_zero]
      have hfp : fsum p = 𝟘 := by rw [hp_eq_q, hfq]
      rcases hex_pos_p with ⟨ip, hip⟩
      have hlt : fsum (fun k => ⊖(p k)) ≺ 𝟘 :=
        fsum_neg_of_exists_lt _
          (fun k => by
            rcases (hpq k).1 with h | h
            · exact Or.inl (lt_neg_of_pos _ h)
            · rw [← h, neg_zeroF]; exact Or.inr rfl)
          ⟨ip, lt_neg_of_pos _ hip⟩
      rw [fsum_neg, hfp, neg_zeroF] at hlt
      exact OF.lt_irrefl 𝟘 hlt

  let w (j : Fin 6) : F := fsum (fun i => p i ⊠ v i j)
  have hw_eq : ∀ j : Fin 6, w j = fsum (fun i => q i ⊠ v i j) := by
    intro j
    have h0 : w j ⊞ (⊖(fsum (fun i => q i ⊠ v i j))) = 𝟘 := by
      unfold w
      rw [← fsum_neg, ← fsum_add]
      have hfn : (fun i => (p i ⊠ v i j) ⊞ (⊖(q i ⊠ v i j))) = (fun i => c i ⊠ v i j) := by
        funext i; rw [← neg_mulF, ← right_distribF, (hpq i).2.2.2]
      rw [hfn, hsum_cv j]
    have h1 := congrArg (fun x => x ⊞ fsum (fun i => q i ⊠ v i j)) h0
    rw [OF.add_assoc, neg_addF, add_zeroF, OF.zero_add] at h1; exact h1

  have hw_nonneg : leF 𝟘 (dot6 w w) := fsum_nonneg _ (fun j => sq_nonnegF (w j))

  have hw_expand : dot6 w w = fsum (fun i => fsum (fun k => (p i ⊠ q k) ⊠ dot6 (v i) (v k))) := by
    unfold dot6
    have h1 : fsum (fun j : Fin 6 => w j ⊠ w j) =
        fsum (fun j : Fin 6 => fsum (fun i : Fin 8 => fsum (fun k : Fin 8 =>
          (p i ⊠ q k) ⊠ (v i j ⊠ v k j)))) := by
      congr 1; funext j
      have hwj : w j ⊠ w j = (fsum (fun i => p i ⊠ v i j)) ⊠ (fsum (fun k => q k ⊠ v k j)) := by
        rw [← hw_eq j]
      rw [hwj, ← fsum_mul_right]
      congr 1; funext i
      rw [← fsum_mul_left]
      congr 1; funext k
      rw [OF.mul_assoc, ← OF.mul_assoc (v i j) (q k) (v k j), OF.mul_comm (v i j) (q k),
          OF.mul_assoc (q k) (v i j) (v k j), ← OF.mul_assoc]
    rw [h1, fsum_comm]
    congr 1; funext i
    rw [fsum_comm]
    congr 1; funext k
    rw [fsum_mul_left]

  have hterm_le : ∀ i k : Fin 8, leF ((p i ⊠ q k) ⊠ dot6 (v i) (v k)) 𝟘 := by
    intro i k
    by_cases hik : i = k
    · subst hik
      rcases (hpq i).2.2.1 with hp0 | hq0
      · rw [hp0, zero_mulF, zero_mulF]; exact Or.inr rfl
      · rw [hq0, mul_zeroF, zero_mulF]; exact Or.inr rfl
    · have hpqk : leF 𝟘 (p i ⊠ q k) := by
        rcases (hpq i).1 with hpi | hpi
        · rcases (hpq k).2.1 with hqk | hqk
          · exact Or.inl (OF.mul_pos _ _ hpi hqk)
          · rw [← hqk, mul_zeroF]; exact Or.inr rfl
        · rw [← hpi, zero_mulF]; exact Or.inr rfl
      exact mul_le_zero_of_nonneg_neg hpqk (hneg_dot i k hik)

  rcases hex_pos_p with ⟨ip, hip⟩
  rcases hex_pos_q with ⟨iq, hiq⟩
  have hne_pq : ip ≠ iq := by
    intro heq; subst heq
    rcases (hpq ip).2.2.1 with hp0 | hq0
    · rw [hp0] at hip; exact OF.lt_irrefl 𝟘 hip
    · rw [hq0] at hiq; exact OF.lt_irrefl 𝟘 hiq

  have hw_lt : dot6 w w ≺ 𝟘 := by
    rw [hw_expand]
    refine fsum_neg_of_exists_lt _ (fun i => ?_) ⟨ip, ?_⟩
    · have hpos : leF 𝟘 (fsum (fun k => ⊖((p i ⊠ q k) ⊠ dot6 (v i) (v k)))) :=
        fsum_nonneg _ (fun k => by
          rcases hterm_le i k with h | h
          · exact Or.inl (pos_neg_of_lt _ h)
          · rw [h, neg_zeroF]; exact Or.inr rfl)
      rw [fsum_neg] at hpos
      rcases hpos with h | h
      · have := lt_neg_of_pos _ h; rw [neg_negF] at this; exact Or.inl this
      · have h1 := congrArg OF.neg h.symm; rw [neg_negF, neg_zeroF] at h1; exact Or.inr h1
    · refine fsum_neg_of_exists_lt _ (fun k => hterm_le ip k) ⟨iq, ?_⟩
      exact mul_neg_of_pos_neg (OF.mul_pos _ _ hip hiq) (hneg_dot ip iq hne_pq)

  exact not_lt_of_le hw_nonneg hw_lt

end SimplexBound

/-! ## Section 4: Group-Theoretic Resonance Theorem -/

private theorem two_pow_gt_add2 : ∀ k : Nat, k ≥ 3 → 2 ^ k > k + 2 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases h : k' = 2
    · subst h; decide
    · have hge : k' ≥ 3 := by omega
      have h1 := ih hge
      have h2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- MAIN THEOREM 3 (Unique Power-of-2 Resonance):
    For m >= 3, |(Z/2^m Z)* / {+-1}| = 2^(m-2) equals m if and only if m = 4. -/
theorem resonance_unique_m4 (m : Nat) (hm : m ≥ 3) :
    2 ^ (m - 2) = m ↔ m = 4 := by
  constructor
  · intro heq
    by_cases h3 : m = 3
    · subst h3; simp at heq
    · by_cases h4 : m = 4
      · exact h4
      · have hk : m - 2 ≥ 3 := by omega
        have hgt := two_pow_gt_add2 (m - 2) hk
        omega
  · intro h4; subst h4; rfl

/-- For m = 5 (32-PSK), NO nontrivial odd linear multiplier mod 32 has order 5 up to sign. -/
theorem no_linear_order5_mod32 :
    ∀ a : Fin 32, a.val % 2 = 1 →
      ((a.val ^ 5) % 32 = 1 ∨ (a.val ^ 5) % 32 = 31) →
      (a.val = 1 ∨ a.val = 31) := by
  decide

/-! ## Section 5: Finite Fields F_8, F_16, F_32 & Exact Codebook Certificates -/

def polyModF2 (a b : Nat) : Nat :=
  let db := Nat.log2 b
  go 32 a db
where
  go : Nat → Nat → Nat → Nat
    | 0, rem, _ => rem
    | fuel + 1, rem, db =>
      if rem == 0 then 0
      else
        let dr := Nat.log2 rem
        if dr < db then rem
        else go fuel (rem ^^^ (b <<< (dr - db))) db

def gfMul (m poly a b : Nat) : Nat :=
  let prod := goMul m a b 0 0
  polyModF2 prod poly
where
  goMul : Nat → Nat → Nat → Nat → Nat → Nat
    | 0, _, _, _, acc => acc
    | fuel + 1, x, y, i, acc =>
      let acc' := if (y >>> i) &&& 1 == 1 then acc ^^^ (x <<< i) else acc
      goMul fuel x y (i + 1) acc'

theorem f8_poly_irreducible :
    ∀ d : Fin 4, 2 ≤ d.val → polyModF2 0b1101 d.val ≠ 0 := by decide

theorem f16_poly_irreducible :
    ∀ d : Fin 8, 2 ≤ d.val → polyModF2 0b10011 d.val ≠ 0 := by decide

theorem f32_poly_irreducible :
    ∀ d : Fin 8, 2 ≤ d.val → polyModF2 0b100101 d.val ≠ 0 := by decide

def frob8  (x : Fin 8)  : Fin 8  := ⟨gfMul 3 0b1101   x.val x.val % 8,  Nat.mod_lt _ (by decide)⟩
def frob16 (x : Fin 16) : Fin 16 := ⟨gfMul 4 0b10011  x.val x.val % 16, Nat.mod_lt _ (by decide)⟩
def frob32 (x : Fin 32) : Fin 32 := ⟨gfMul 5 0b100101 x.val x.val % 32, Nat.mod_lt _ (by decide)⟩

theorem frob8_order3  : ∀ x : Fin 8,  frob8 (frob8 (frob8 x)) = x := by decide
theorem frob16_order4 : ∀ x : Fin 16, frob16 (frob16 (frob16 (frob16 x))) = x := by decide
theorem frob32_order5 : ∀ x : Fin 32, frob32 (frob32 (frob32 (frob32 (frob32 x)))) = x := by decide

/-! ### m = 3: F_8 Frobenius Code Optimality Certificate -/

def P8_arr : Array Nat := #[0, 2, 5, 7, 3, 1, 6, 4]
def ell8_arr : Array Nat := #[0, 6, 1, 7, 2, 4, 3, 5]

def P8 (k : Fin 8) : Fin 8 := ⟨P8_arr.getD k.val 0 % 8, Nat.mod_lt _ (by decide)⟩
def ell8 (k : Fin 8) : Fin 8 := ⟨ell8_arr.getD k.val 0 % 8, Nat.mod_lt _ (by decide)⟩

def P8_xor (k : Fin 8) : Nat :=
  let a := k.val &&& 1
  let b := (k.val >>> 1) &&& 1
  let c := (k.val >>> 2) &&& 1
  (b ^^^ c) ||| ((a ^^^ c) <<< 1) ||| (b <<< 2)

theorem f8_bijective_P8     : ∀ y : Fin 8, ∃ x : Fin 8, P8 x = y := by decide
theorem f8_bijective_ell8   : ∀ y : Fin 8, ∃ x : Fin 8, ell8 x = y := by decide
theorem f8_frobenius_conj   : ∀ x : Fin 8, P8 (ell8 x) = ell8 (frob8 x) := by decide
theorem f8_order3           : ∀ k : Fin 8, P8 (P8 (P8 k)) = k := by decide
theorem f8_xor_hardware_eq  : ∀ k : Fin 8, (P8 k).val = P8_xor k := by decide

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if c ≤ x then (c, x, y)
  else if c ≤ y then (x, c, y)
  else (x, y, c)

def f8PairType (u v : Fin 8) : Nat × Nat × Nat :=
  sort3 (cdist8 u v) (cdist8 (P8 u) (P8 v)) (cdist8 (P8 (P8 u)) (P8 (P8 v)))

def f8PairProd (u v : Fin 8) : ZSqrt2 :=
  tripleProd8 (cdist8 u v) (cdist8 (P8 u) (P8 v)) (cdist8 (P8 (P8 u)) (P8 (P8 v)))

def f8PairEuclid (u v : Fin 8) : ZSqrt2 :=
  chord2_8 (cdist8 u v) + chord2_8 (cdist8 (P8 u) (P8 v)) + chord2_8 (cdist8 (P8 (P8 u)) (P8 (P8 v)))

theorem f8_achieves_dprod_4 :
    ∀ u v : Fin 8, u ≠ v → ZSqrt2.ge (f8PairProd u v) ⟨4, 0⟩ = true := by decide

theorem f8_achieves_de2_6 :
    ∀ u v : Fin 8, u ≠ v → ZSqrt2.ge (f8PairEuclid u v) ⟨6, 0⟩ = true := by decide

theorem f8_exact_28_pair_spectrum :
    let countType (t : Nat × Nat × Nat) : Nat :=
      sumFin8 (fun u => sumFin8 (fun v => b2n (u.val < v.val && f8PairType u v == t)))
    countType (1, 2, 3) = 12 ∧ countType (1, 3, 4) = 12 ∧ countType (2, 2, 2) = 4 := by
  decide

def lcd113Prod (u v : Fin 8) : ZSqrt2 :=
  let u3 : Fin 8 := ⟨(3 * u.val) % 8, Nat.mod_lt _ (by decide)⟩
  let v3 : Fin 8 := ⟨(3 * v.val) % 8, Nat.mod_lt _ (by decide)⟩
  tripleProd8 (cdist8 u v) (cdist8 u v) (cdist8 u3 v3)

theorem lcd113_min_prod_strictly_lt_4 :
    lcd113Prod ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨4, -2⟩ ∧
    ZSqrt2.gt ⟨4, 0⟩ (lcd113Prod ⟨0, by decide⟩ ⟨1, by decide⟩) = true := by
  decide

/-! ### m = 4: Resonant Linear-Cyclic (1,3,5,7) & Strict F_16 Frobenius Certificates -/

def P16_res (k : Fin 16) : Fin 16 := ⟨(3 * k.val) % 16, Nat.mod_lt _ (by decide)⟩

def P16_frob_arr : Array Nat := #[0, 11, 4, 9, 6, 1, 14, 7, 10, 3, 15, 12, 5, 8, 2, 13]
def ell16_arr    : Array Nat := #[0, 7, 11, 5, 12, 1, 9, 3, 13, 6, 15, 4, 8, 14, 2, 10]

def P16_frob (k : Fin 16) : Fin 16 := ⟨P16_frob_arr.getD k.val 0 % 16, Nat.mod_lt _ (by decide)⟩
def ell16    (k : Fin 16) : Fin 16 := ⟨ell16_arr.getD k.val 0 % 16, Nat.mod_lt _ (by decide)⟩

theorem f16_res_bijective  : ∀ y : Fin 16, ∃ x : Fin 16, P16_res x = y := by decide
theorem f16_res_order4     : ∀ k : Fin 16, P16_res (P16_res (P16_res (P16_res k))) = k := by decide
theorem f16_frob_bijective : ∀ y : Fin 16, ∃ x : Fin 16, P16_frob x = y := by decide
theorem f16_ell_bijective  : ∀ y : Fin 16, ∃ x : Fin 16, ell16 x = y := by decide
theorem f16_frobenius_conj : ∀ x : Fin 16, P16_frob (ell16 x) = ell16 (frob16 x) := by decide
theorem f16_frob_order4    : ∀ k : Fin 16, P16_frob (P16_frob (P16_frob (P16_frob k))) = k := by decide

theorem f16_cycle_type_distinction :
    let fin16All : List (Fin 16) := List.finRange 16
    let cnt2 (P : Fin 16 → Fin 16) := (fin16All.filter (fun x => P x != x && P (P x) == x)).length
    cnt2 P16_res = 6 ∧ cnt2 P16_frob = 2 := by
  decide

/-! ### m = 5: F_32 Frobenius Code Certificate & Universal 32-PSK LCD Separation -/

def P32_frob_arr : Array Nat := #[
  0, 10, 29, 21, 7, 2, 20, 12, 31, 9, 26, 14, 23, 5, 19, 3,
  24, 30, 13, 16, 1, 8, 25, 28, 11, 17, 6, 22, 4, 18, 27, 15]
def ell32_arr : Array Nat := #[
  0, 9, 23, 31, 28, 15, 16, 30, 10, 18, 26, 13, 21, 7, 6, 5,
  4, 3, 29, 1, 24, 27, 14, 25, 17, 19, 8, 12, 22, 11, 20, 2]

def P32_frob (k : Fin 32) : Fin 32 := ⟨P32_frob_arr.getD k.val 0 % 32, Nat.mod_lt _ (by decide)⟩
def ell32    (k : Fin 32) : Fin 32 := ⟨ell32_arr.getD k.val 0 % 32, Nat.mod_lt _ (by decide)⟩

theorem f32_frob_bijective : ∀ y : Fin 32, ∃ x : Fin 32, P32_frob x = y := by decide
theorem f32_ell_bijective  : ∀ y : Fin 32, ∃ x : Fin 32, ell32 x = y := by decide
theorem f32_frobenius_conj : ∀ x : Fin 32, P32_frob (ell32 x) = ell32 (frob32 x) := by decide
theorem f32_frob_order5 :
    ∀ k : Fin 32, P32_frob (P32_frob (P32_frob (P32_frob (P32_frob k)))) = k := by decide

theorem f32_reflection_symmetry :
    ∀ x : Fin 32,
      (P32_frob ⟨(41 - x.val) % 32, Nat.mod_lt _ (by decide)⟩).val =
      (41 - (P32_frob x).val) % 32 := by
  decide

def cdist32 (a b : Fin 32) : Nat :=
  let d1 := (a.val + 32 - b.val) % 32
  let d2 := (b.val + 32 - a.val) % 32
  if d1 ≤ d2 then d1 else d2

/-- Exact integer bounds floor/ceil(10000 * 4*sin^2(d*pi/32)) for d in 0..16. -/
def chord32_lo : Nat → Nat
  | 0  => 0     | 1  => 384   | 2  => 1522  | 3  => 3370  | 4  => 5857
  | 5  => 8888  | 6  => 12346 | 7  => 16098 | 8  => 20000 | 9  => 23901
  | 10 => 27653 | 11 => 31111 | 12 => 34142 | 13 => 36629 | 14 => 38477
  | 15 => 39615 | 16 => 40000 | _  => 0

def chord32_hi : Nat → Nat
  | 0  => 0     | 1  => 385   | 2  => 1523  | 3  => 3371  | 4  => 5858
  | 5  => 8889  | 6  => 12347 | 7  => 16099 | 8  => 20000 | 9  => 23902
  | 10 => 27654 | 11 => 31112 | 12 => 34143 | 13 => 36630 | 14 => 38478
  | 15 => 39616 | 16 => 40000 | _  => 0

def f32ProdLo (u v : Fin 32) : Nat :=
  let u1 := P32_frob u; let v1 := P32_frob v
  let u2 := P32_frob u1; let v2 := P32_frob v1
  let u3 := P32_frob u2; let v3 := P32_frob v2
  let u4 := P32_frob u3; let v4 := P32_frob v3
  chord32_lo (cdist32 u v) * chord32_lo (cdist32 u1 v1) *
  chord32_lo (cdist32 u2 v2) * chord32_lo (cdist32 u3 v3) *
  chord32_lo (cdist32 u4 v4)

/-- Rigorous integer-interval certificate: EVERY distinct pair of F32_frob has
    10^20 * d_prod >= 20150000000000000000 (d_prod >= 0.2015). -/
theorem f32_frob_dprod_cert :
    ∀ u v : Fin 32, u ≠ v → f32ProdLo u v ≥ 20150000000000000000 := by
  decide

/-- Universal LCD Upper Bound (m = 5): EVERY proper 32-PSK LCD code
    (1, 2*i1+1, 2*i2+1, 2*i3+1, 2*i4+1) mod 32 has a nonzero difference dk in 1..16
    whose upper-bounded product distance is <= 13610000000000000000 (d_prod <= 0.1361),
    strictly below F32_frob's certified lower bound of 0.2015! -/
def lcd32ProdHi (a1 a2 a3 a4 dk : Nat) : Nat :=
  let cd (x : Nat) := let r := x % 32; if r ≤ 16 then r else 32 - r
  chord32_hi (cd dk) * chord32_hi (cd (a1 * dk)) * chord32_hi (cd (a2 * dk)) *
  chord32_hi (cd (a3 * dk)) * chord32_hi (cd (a4 * dk))

theorem f32_all_proper_lcd_le_01361 :
    ∀ i1 i2 i3 i4 : Fin 8,
      i1.val ≤ i2.val → i2.val ≤ i3.val → i3.val ≤ i4.val →
      ∃ dk : Fin 16,
        lcd32ProdHi (2 * i1.val + 1) (2 * i2.val + 1) (2 * i3.val + 1) (2 * i4.val + 1) (dk.val + 1)
          ≤ 13610000000000000000 := by
  decide

end FrobeniusMod

#print axioms FrobeniusMod.m3_parity_obstruction
#print axioms FrobeniusMod.m3_simplex_bound
#print axioms FrobeniusMod.resonance_unique_m4
#print axioms FrobeniusMod.no_linear_order5_mod32
#print axioms FrobeniusMod.f8_achieves_dprod_4
#print axioms FrobeniusMod.f8_achieves_de2_6
#print axioms FrobeniusMod.f8_exact_28_pair_spectrum
#print axioms FrobeniusMod.lcd113_min_prod_strictly_lt_4
#print axioms FrobeniusMod.f16_frobenius_conj
#print axioms FrobeniusMod.f16_cycle_type_distinction
#print axioms FrobeniusMod.f32_frobenius_conj
#print axioms FrobeniusMod.f32_reflection_symmetry
#print axioms FrobeniusMod.f32_frob_dprod_cert
#print axioms FrobeniusMod.f32_all_proper_lcd_le_01361
