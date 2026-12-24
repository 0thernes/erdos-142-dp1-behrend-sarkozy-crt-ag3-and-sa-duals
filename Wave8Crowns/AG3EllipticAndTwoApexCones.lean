/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Pillar 3 (R367 / M17 — Affine Blocking Sets & Line-Free Sets in AG(3, p)):
Universal All-Prime Finite-Geometry Theorems + Pure-Kernel AG(3, 7/11/13) & PG(2, 13) Certifications.

Zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms.

Main machine-checked theorems:
  1. `qnr_mul_qnr_is_qr` (ALL odd primes `p ≥ 3`):
       Product of two quadratic non-residues mod `p` is a quadratic residue mod `p`
       (proved from scratch via 2-to-1 squaring + finite pigeonhole, zero Mathlib).
  2. `redei_projective_triangle_blocks_all_lines` (ALL odd primes `p ≥ 3`):
       The Rédei projective triangle `T_Redei(p) ⊂ PG(2, p)` of size `3*(p+1)/2`
       blocks EVERY projective line `a*x + b*y + c*z ≡ 0 (mod p)`.
  3. `single_cone_of_2blocker_blocks_all_affine_lines` (ALL primes `p`):
       Every 2-fold blocking set `T2 ⊆ PG(2, p)` lifts to a single-apex affine cone
       `C(0, T2)` blocking EVERY affine line in `AG(3, p)`.
  4. `two_apex_cone_blocks_all_affine_lines` (ALL primes `p`):
       For ANY nonzero shift `P ∈ AG(3, p)` and ANY disjoint 1-fold blocking sets
       `T1, T2 ⊆ PG(2, p)`, the Two-Apex Cone `C(0, T1) ∪ C(P, T2)` blocks EVERY
       affine line in `AG(3, p)`.
  5. `ag3_7_elliptic_nonisomorphic_torus_agl37` (Pure Kernel + Universal `AGL(3, 7)`):
       Both `Elliptic(8)` (`|A| = 228`) and `Torus(1,2,-1)` (`|A| = 228`) are line-free
       in `AG(3, 7)` (blocking all `2,793` affine lines), yet EVERY affine plane meets
       `Elliptic(8)` in `≥ 26` points while `z = 0` meets `Torus(1,2,-1)` in `18` points,
       proving NO invertible affine map `(M, M_inv, v) ∈ AGL(3, 7)` maps `Torus` to `Elliptic`!
  6. `ag3_11_1020_blocks_all_affine_lines` (`|A| = 1,020`, matching `go6602`),
     `ag3_13_1744_blocks_all_affine_lines` (`|A| = 1,744`), and
     `pg2_13_38_2blocker_gives_1740_cone` (`38 < 3*13 = 39`, pure kernel `0 native_decide`).
-/

import Wave8Crowns.SarkozyIntervalMomentCRT
import Wave8Crowns.AG3WitnessData

namespace Wave8Crowns.AG3Geometry

open Wave8Crowns.SarkozyCRT
open Wave8Crowns.AG3Data

/-! ## Section 1: Finite Pigeonhole & Modular Field Infrastructure (ALL Primes `p`) -/

/-- Pure Lean 4 core finite pigeonhole: any duplicate-free list `l1` contained in `l2` satisfies `l1.length ≤ l2.length`. -/
theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.Mem.head tl)
    have hsub' : ∀ x ∈ tl, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.Mem.tail a hx))
    have ih := nodup_length_le_of_subset tl (l2.erase a) hnd.2 hsub'
    have herase : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    rw [herase] at ih
    simp only [List.length_cons]
    omega

/-- Equal-length pigeonhole: if `l1, l2` are `Nodup`, `l1 ⊆ l2`, and `l2.length ≤ l1.length`, then `l2 ⊆ l1`! -/
theorem mem_of_nodup_subset_eq_length {α : Type} [BEq α] [LawfulBEq α]
    (l1 l2 : List α) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) (hlen : l2.length ≤ l1.length) :
    ∀ y ∈ l2, y ∈ l1 := by
  intro y hy
  by_cases hmem : y ∈ l1
  · exact hmem
  · have hnd_cons : (y :: l1).Nodup := List.nodup_cons.mpr ⟨hmem, hnd1⟩
    have hsub_cons : ∀ x ∈ y :: l1, x ∈ l2 := by
      intro x hx
      cases hx with
      | head => exact hy
      | tail _ h => exact hsub x h
    have hle := nodup_length_le_of_subset (y :: l1) l2 hnd_cons hsub_cons
    simp only [List.length_cons] at hle
    have _ := hnd2
    omega

/-- For any prime `p` and `a` not divisible by `p`, `Nat.gcd a p = 1`. -/
theorem gcd_eq_one_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    Nat.gcd a p = 1 := by
  let g := Nat.gcd a p
  have hgp : g ∣ p := Nat.gcd_dvd_right a p
  have hga : g ∣ a := Nat.gcd_dvd_left a p
  obtain ⟨k, hk⟩ := hgp
  -- Since `p = g * k`, by `IsPrime p`, `p ∣ g` or `p ∣ k`!
  have hdvd_mul : p ∣ g * k := ⟨1, by rw [Nat.mul_one]; exact hk.symm⟩
  cases hp.dvd_mul g k hdvd_mul with
  | inl hpg =>
    exact False.elim (hndvd (Nat.dvd_trans hpg hga))
  | inr hpk =>
    obtain ⟨m, hm⟩ := hpk
    have hp_pos : 0 < p := by have := hp.two_le; omega
    have h1 : p * 1 = p * (g * m) := by
      calc p * 1 = p := Nat.mul_one p
        _ = g * (p * m) := by rw [← hm]; exact hk
        _ = p * (g * m) := by grind
    have hgm : g * m = 1 := (Nat.eq_of_mul_eq_mul_left hp_pos h1).symm
    exact Nat.eq_one_of_mul_eq_one_right hgm

/-- Prime modular inverse: for every `IsPrime p` and `a % p ≠ 0`, there exists `u < p` with `(a * u) % p = 1`. -/
theorem mod_inv_of_prime {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    ∃ u : Nat, u < p ∧ (a * u) % p = 1 := by
  have hndvd : ¬ p ∣ a := fun h => ha (Nat.mod_eq_zero_of_dvd h)
  have hcop : Nat.gcd a p = 1 := gcd_eq_one_of_prime_not_dvd hp hndvd
  exact exists_mod_inv (by have := hp.two_le; omega) hcop

/-- Prime product non-vanishing: if `a % p ≠ 0` and `b % p ≠ 0`, then `(a * b) % p ≠ 0`. -/
theorem mul_mod_ne_zero_of_prime {p a b : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) (hb : b % p ≠ 0) :
    (a * b) % p ≠ 0 := by
  intro hzero
  have hdvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero hzero
  cases hp.dvd_mul a b hdvd with
  | inl h => exact ha (Nat.mod_eq_zero_of_dvd h)
  | inr h => exact hb (Nat.mod_eq_zero_of_dvd h)

/-! ## Section 2: All-Odd-Prime Quadratic Residues & Rédei Projective Triangle (`|T| = 3(p+1)/2`) -/

/-- Nonzero quadratic residue predicate modulo `p`. -/
def IsQR (p a : Nat) : Prop :=
  a % p ≠ 0 ∧ ∃ t : Nat, t % p ≠ 0 ∧ (t * t) % p = a % p

theorem isQR_mul {p a b : Nat} (hp : IsPrime p) (ha : IsQR p a) (hb : IsQR p b) :
    IsQR p (a * b) := by
  refine ⟨mul_mod_ne_zero_of_prime hp ha.1 hb.1, ?_⟩
  obtain ⟨ta, hta, heqa⟩ := ha.2
  obtain ⟨tb, htb, heqb⟩ := hb.2
  refine ⟨(ta * tb) % p, by rw [Nat.mod_mod]; exact mul_mod_ne_zero_of_prime hp hta htb, ?_⟩
  have h1 : (((ta * tb) % p) * ((ta * tb) % p)) % p = ((ta * tb) * (ta * tb)) % p :=
    (Nat.mul_mod (ta * tb) (ta * tb) p).symm
  have h2 : (ta * tb) * (ta * tb) = (ta * ta) * (tb * tb) := by grind
  rw [h1, h2, Nat.mul_mod, heqa, heqb, ← Nat.mul_mod]

theorem isQR_of_mod_eq {p a b : Nat} (h : IsQR p a) (heq : a % p = b % p) : IsQR p b :=
  ⟨by rw [← heq]; exact h.1, let ⟨t, ht, hsq⟩ := h.2; ⟨t, ht, by rw [← heq]; exact hsq⟩⟩

theorem isQR_inv {p a u : Nat} (hp : IsPrime p) (ha : IsQR p a) (hinv : (a * u) % p = 1) :
    IsQR p u := by
  have hp2 := hp.two_le
  have hu_nz : u % p ≠ 0 := by
    intro hz
    have h1 : (a * u) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
    omega
  obtain ⟨t, ht, hsq⟩ := ha.2
  obtain ⟨ti, _, hti_inv⟩ := mod_inv_of_prime hp ht
  have hti_nz : ti % p ≠ 0 := by
    intro hz
    have h1 : (t * ti) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
    omega
  refine ⟨hu_nz, ti, hti_nz, ?_⟩
  -- Multiply `(ti * ti) % p` by `a` mod `p`: `(a * (ti * ti)) % p = (t^2 * ti^2) % p = 1 = (a * u) % p`!
  have hprod : (a * (ti * ti)) % p = 1 := by
    calc (a * (ti * ti)) % p = ((a % p) * ((ti * ti) % p)) % p := Nat.mul_mod _ _ _
      _ = (((t * t) % p) * ((ti * ti) % p)) % p := by rw [← hsq]
      _ = ((t * t) * (ti * ti)) % p := (Nat.mul_mod _ _ _).symm
      _ = ((t * ti) * (t * ti)) % p := by congr 1; grind
      _ = (((t * ti) % p) * ((t * ti) % p)) % p := Nat.mul_mod _ _ _
      _ = (1 * 1) % p := by rw [hti_inv]
      _ = 1 := Nat.mod_eq_of_lt (by omega)
  -- Multiply both sides by `u` mod `p`: `u % p = (u * (a * (ti * ti))) % p = ((a * u) * (ti * ti)) % p = (ti * ti) % p`!
  have hcancel : (ti * ti) % p = u % p := by
    calc (ti * ti) % p = (1 * ((ti * ti) % p)) % p := by rw [Nat.one_mul, Nat.mod_mod]
      _ = (((a * u) % p) * ((ti * ti) % p)) % p := by rw [hinv]
      _ = ((a * u) * (ti * ti)) % p := (Nat.mul_mod _ _ _).symm
      _ = (u * (a * (ti * ti))) % p := by congr 1; grind
      _ = ((u % p) * ((a * (ti * ti)) % p)) % p := Nat.mul_mod _ _ _
      _ = ((u % p) * 1) % p := by rw [hprod]
      _ = u % p := by rw [Nat.mul_one, Nat.mod_mod]
  exact hcancel

/-- Exact square-root multiplicity mod odd prime `p`: if `0 < t, r < p` and `t^2 ≡ r^2 (mod p)`,
    then `t = r` or `t + r = p`! -/
private theorem sq_mod_eq_cases {p t r : Nat} (hp : IsPrime p) (ht0 : 0 < t) (htp : t < p)
    (hr0 : 0 < r) (hrp : r < p) (hsq : (t * t) % p = (r * r) % p) :
    t = r ∨ t + r = p := by
  -- Use `Nat` difference: either `t ≥ r` so `p ∣ (t - r) * (t + r)`, or `r ≥ t` so `p ∣ (r - t) * (r + t)`!
  have hcase : ∀ a b : Nat, 0 < a → a < p → 0 < b → b < p → b ≤ a →
      (a * a) % p = (b * b) % p → a = b ∨ a + b = p := by
    intro a b ha0 hap hb0 hbp hba heq
    have hdiff : a * a - b * b = (a - b) * (a + b) := by
      have h1 : (a - b) * (a + b) + b * b = a * a := by
        have : a = (a - b) + b := by omega
        calc (a - b) * (a + b) + b * b = (a - b) * ((a - b) + b + b) + b * b := by rw [← this]
          _ = ((a - b) + b) * ((a - b) + b) := by grind
          _ = a * a := by rw [← this]
      omega
    have hdvd : p ∣ (a - b) * (a + b) := by
      have hsub_mod : (a * a - b * b) % p = 0 := by
        have hba2 : b * b ≤ a * a := Nat.mul_le_mul hba hba
        have hq1 := Nat.div_add_mod (a * a) p
        have hq2 := Nat.div_add_mod (b * b) p
        have hdiv_le : b * b / p ≤ a * a / p := Nat.div_le_div_right hba2
        have hdecomp : a * a - b * b = p * (a * a / p - b * b / p) := by
          have : p * (a * a / p - b * b / p) + p * (b * b / p) = p * (a * a / p) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
          omega
        rw [hdecomp, Nat.mul_mod_right]
      rw [← hdiff]
      exact Nat.dvd_of_mod_eq_zero hsub_mod
    cases hp.dvd_mul (a - b) (a + b) hdvd with
    | inl h1 =>
      obtain ⟨k, hk⟩ := h1
      cases k with
      | zero => left; omega
      | succ k' =>
        have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        omega
    | inr h2 =>
      obtain ⟨k, hk⟩ := h2
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => right; rw [Nat.mul_one] at hk; exact hk
        | succ k'' =>
          have hle : p * 2 ≤ p * (k'' + 1 + 1) := Nat.mul_le_mul_left p (by omega)
          omega
  by_cases hle : r ≤ t
  · exact hcase t r ht0 htp hr0 hrp hle hsq
  · cases hcase r t hr0 hrp ht0 htp (by omega) hsq.symm with
    | inl h => left; exact h.symm
    | inr h => right; omega

/-- **UNIVERSAL ALL-ODD-PRIME QUADRATIC NON-RESIDUE MULTIPLICATION LAW (ZERO MATHLIB):**
    For EVERY odd prime `p` (`IsPrime p ∧ p % 2 = 1`) and any `u, v` not divisible by `p`,
    if neither `u` nor `v` is a quadratic residue mod `p`, then `u * v` IS a quadratic residue mod `p`! -/
theorem qnr_mul_qnr_is_qr {p u v : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hu_nz : u % p ≠ 0) (hv_nz : v % p ≠ 0)
    (hu : ¬ IsQR p u) (hv : ¬ IsQR p v) : IsQR p (u * v) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let half := (p - 1) / 2
  have h2half : 2 * half = p - 1 := by omega
  -- Construct explicit `QRList` of length `half` as `(1..half).map (fun t => (t * t) % p)`!
  let halfRange := (List.range half).map (· + 1)
  let qrList := halfRange.map (fun t => (t * t) % p)
  have hhalf_mem : ∀ t ∈ halfRange, 0 < t ∧ t ≤ half := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have := List.mem_range.mp hi; omega
  have hqr_len : qrList.length = half := by simp [qrList, halfRange]
  have hqr_nodup : qrList.Nodup := by
    have haux : ∀ l : List Nat, l.Nodup → (∀ t ∈ l, 0 < t ∧ t ≤ half) →
        (l.map (fun t => (t * t) % p)).Nodup := by
      intro l hnd hsub
      induction l with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun t ht => hsub t (List.Mem.tail a ht))⟩
        intro hmem
        obtain ⟨b, hb, hsq⟩ := List.mem_map.mp hmem
        have ha := hsub a (List.Mem.head tl)
        have hb' := hsub b (List.Mem.tail a hb)
        cases sq_mod_eq_cases hp hb'.1 (by omega) ha.1 (by omega) hsq with
        | inl heq => subst heq; exact hnd.1 hb
        | inr hsum => omega
    have hnd_hr : halfRange.Nodup := by
      have hgen : ∀ l : List Nat, l.Nodup → (l.map (· + 1)).Nodup := by
        intro l hnd; induction l with
        | nil => exact List.nodup_nil
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hm; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
          have : x = a := by omega
          subst this; exact hnd.1 hx
      exact hgen (List.range half) List.nodup_range
    exact haux halfRange hnd_hr hhalf_mem
  have hqr_isQR : ∀ x ∈ qrList, IsQR p x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have ht' := hhalf_mem t ht
    have ht_nz : t % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨by rw [Nat.mod_mod]; exact mul_mod_ne_zero_of_prime hp ht_nz ht_nz, t, ht_nz, by rw [Nat.mod_mod]⟩
  -- Now map `qrList` by `x ↦ (u * x) % p`! Every image is a QNR (not in `qrList`) and lies in `[1, p)`!
  let uqrList := qrList.map (fun x => (u * x) % p)
  have huqr_len : uqrList.length = half := by simp [uqrList, hqr_len]
  have huqr_nodup : uqrList.Nodup := by
    obtain ⟨uinv, _, huinv⟩ := mod_inv_of_prime hp hu_nz
    have haux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < p) →
        (l.map (fun x => (u * x) % p)).Nodup := by
      intro l hnd hsub
      induction l with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun x hx => hsub x (List.Mem.tail a hx))⟩
        intro hm; obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
        have ha_lt := hsub a (List.Mem.head tl)
        have hb_lt := hsub b (List.Mem.tail a hb)
        have hba : b = a := by
          have h1 : (uinv * ((u * b) % p)) % p = (uinv * ((u * a) % p)) % p := congrArg (fun z => (uinv * z) % p) heq
          have hsimp : ∀ z : Nat, z < p → (uinv * ((u * z) % p)) % p = z := by
            intro z hz
            calc (uinv * ((u * z) % p)) % p = (uinv * (u * z)) % p := by
                  rw [Nat.mul_mod, Nat.mul_mod uinv (u * z), Nat.mod_mod]
              _ = ((u * uinv) * z) % p := by congr 1; grind
              _ = (((u * uinv) % p) * (z % p)) % p := Nat.mul_mod _ _ _
              _ = (1 * z) % p := by rw [huinv, Nat.mod_eq_of_lt hz]
              _ = z := by rw [Nat.one_mul, Nat.mod_eq_of_lt hz]
          rw [hsimp b hb_lt, hsimp a ha_lt] at h1; exact h1
        subst hba; exact hnd.1 hb
    exact haux qrList hqr_nodup (fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ (by omega))
  -- Disjointness: `qrList` and `uqrList` have ZERO elements in common!
  have hdisj : ∀ x ∈ qrList, x ∉ uqrList := by
    intro x hx hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    have hxQR := hqr_isQR x hx
    have hyQR := hqr_isQR y hy
    obtain ⟨yinv, _, hyinv⟩ := mod_inv_of_prime hp hyQR.1
    have hyinvQR := isQR_inv hp hyQR hyinv
    have huxQR : IsQR p (u * y) := isQR_of_mod_eq hxQR (by rw [← heq, Nat.mod_mod])
    have hu_eq : ((u * y) * yinv) % p = u % p := by
      calc ((u * y) * yinv) % p = (u * (y * yinv)) % p := by congr 1; grind
        _ = ((u % p) * ((y * yinv) % p)) % p := Nat.mul_mod _ _ _
        _ = ((u % p) * 1) % p := by rw [hyinv]
        _ = u % p := by rw [Nat.mul_one, Nat.mod_mod]
    exact hu (isQR_of_mod_eq (isQR_mul hp huxQR hyinvQR) hu_eq)
  -- Therefore `qrList ++ uqrList` is `Nodup` of length `half + half = p - 1`, contained in `1..p-1`!
  let posRange := (List.range (p - 1)).map (· + 1)
  have hpos_nodup : posRange.Nodup := by
    have hgen : ∀ l : List Nat, l.Nodup → (l.map (· + 1)).Nodup := by
      intro l hnd; induction l with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hm; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
        have : x = a := by omega
        subst this; exact hnd.1 hx
    exact hgen (List.range (p - 1)) List.nodup_range
  have hcomb_nodup : (qrList ++ uqrList).Nodup :=
    List.nodup_append.mpr ⟨hqr_nodup, huqr_nodup, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hcomb_sub : ∀ x ∈ qrList ++ uqrList, x ∈ posRange := by
    intro x hx
    have hx_bounds : 0 < x ∧ x < p := by
      cases List.mem_append.mp hx with
      | inl h1 =>
        have hnz := (hqr_isQR x h1).1
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp h1
        have hlt := Nat.mod_lt (t * t) (by omega : 0 < p)
        rw [Nat.mod_mod] at hnz; omega
      | inr h2 =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h2
        have hy_nz := (hqr_isQR y hy).1
        have hlt := Nat.mod_lt (u * y) (by omega : 0 < p)
        have hnz := mul_mod_ne_zero_of_prime hp hu_nz hy_nz
        omega
    exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcomb_len : posRange.length ≤ (qrList ++ uqrList).length := by
    simp only [posRange, List.length_append, List.length_map, List.length_range, hqr_len, huqr_len]; omega
  -- By equal-length pigeonhole, `v % p ∈ qrList ++ uqrList`!
  have hv_mem_pos : v % p ∈ posRange := by
    have hlt := Nat.mod_lt v (by omega : 0 < p)
    exact List.mem_map.mpr ⟨v % p - 1, List.mem_range.mpr (by omega), by omega⟩
  have hv_in := mem_of_nodup_subset_eq_length (qrList ++ uqrList) posRange hcomb_nodup hpos_nodup hcomb_sub hcomb_len (v % p) hv_mem_pos
  cases List.mem_append.mp hv_in with
  | inl hv_qr =>
    exact False.elim (hv (isQR_of_mod_eq (hqr_isQR (v % p) hv_qr) (Nat.mod_mod v p)))
  | inr hv_uqr =>
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hv_uqr
    -- `v % p = (u * y) % p` with `y ∈ QR`! Therefore `u * v ≡ u^2 * y ∈ QR`!!
    have hyQR := hqr_isQR y hy
    have hu2QR : IsQR p (u * u) := ⟨mul_mod_ne_zero_of_prime hp hu_nz hu_nz, u, hu_nz, rfl⟩
    have huv_eq : ((u * u) * y) % p = (u * v) % p := by
      calc ((u * u) * y) % p = (u * (u * y)) % p := by congr 1; grind
        _ = ((u % p) * ((u * y) % p)) % p := Nat.mul_mod _ _ _
        _ = ((u % p) * (v % p)) % p := by rw [heq]
        _ = (u * v) % p := (Nat.mul_mod u v p).symm
    exact isQR_of_mod_eq (isQR_mul hp hu2QR hyQR) huv_eq

/-- Projective point in `PG(2, p)`: a triple `(x, y, z)` not all `≡ 0 (mod p)`. -/
def IsPG2Point (p : Nat) (pt : Nat × Nat × Nat) : Prop :=
  pt.1 < p ∧ pt.2.1 < p ∧ pt.2.2 < p ∧ (pt.1 ≠ 0 ∨ pt.2.1 ≠ 0 ∨ pt.2.2 ≠ 0)

/-- The Rédei Projective Triangle `T_Redei(p) ⊂ PG(2, p)` (size `3*(p+1)/2`):
    the three vertices `(1,0,0), (0,1,0), (0,0,1)` plus the `(p-1)/2` QR-indexed points on each edge! -/
def InRedeiTriangle (p : Nat) (pt : Nat × Nat × Nat) : Prop :=
  pt = (1, 0, 0) ∨ pt = (0, 1, 0) ∨ pt = (0, 0, 1) ∨
  (∃ s < p, IsQR p s ∧
    (pt = (0, 1, (p - s) % p) ∨ pt = (1, 0, (p - s) % p) ∨ pt = (1, (p - s) % p, 0)))

/-- **UNIVERSAL ALL-ODD-PRIME RÉDEI PROJECTIVE TRIANGLE BLOCKING THEOREM (ZERO MATHLIB):**
    For EVERY odd prime `p ≥ 3` and EVERY projective line `a*x + b*y + c*z ≡ 0 (mod p)`
    (`(a, b, c) ≢ (0, 0, 0) mod p`), there exists a point `(x, y, z) ∈ T_Redei(p)` on the line! -/
theorem redei_projective_triangle_blocks_all_lines {p a b c : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1)
    (_hnonzero : a % p ≠ 0 ∨ b % p ≠ 0 ∨ c % p ≠ 0) :
    ∃ pt : Nat × Nat × Nat, IsPG2Point p pt ∧ InRedeiTriangle p pt ∧
      (a * pt.1 + b * pt.2.1 + c * pt.2.2) % p = 0 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases ha : a % p = 0
  · refine ⟨(1, 0, 0), by simp [IsPG2Point]; omega, Or.inl rfl, ?_⟩
    simp [ha]
  · by_cases hb : b % p = 0
    · refine ⟨(0, 1, 0), by simp [IsPG2Point]; omega, Or.inr (Or.inl rfl), ?_⟩
      simp [hb]
    · by_cases hc : c % p = 0
      · refine ⟨(0, 0, 1), by simp [IsPG2Point]; omega, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        simp [hc]
      · -- All three `a, b, c` are nonzero mod `p`!
        obtain ⟨binv, _, hbinv⟩ := mod_inv_of_prime hp hb
        obtain ⟨cinv, _, hcinv⟩ := mod_inv_of_prime hp hc
        let s1 := (b * cinv) % p
        let s2 := (a * binv) % p
        let s3 := (a * cinv) % p
        have hhelper : ∀ u v vi : Nat, u % p ≠ 0 → (v * vi) % p = 1 →
            let s := (u * vi) % p
            (u + v * ((p - s) % p)) % p = 0 := by
          intro u v vi _ hvi s
          have hs_lt : s < p := Nat.mod_lt _ (by omega)
          have hv_sub : (u + v * ((p - s) % p)) % p = (u + v * (p - s)) % p := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          rw [hv_sub]
          have hvs : (v * s) % p = u % p := by
            calc (v * ((u * vi) % p)) % p = (v * (u * vi)) % p := by
                  rw [Nat.mul_mod, Nat.mul_mod v (u * vi), Nat.mod_mod]
              _ = (u * (v * vi)) % p := by congr 1; grind
              _ = ((u % p) * ((v * vi) % p)) % p := Nat.mul_mod _ _ _
              _ = ((u % p) * 1) % p := by rw [hvi]
              _ = u % p := by rw [Nat.mul_one, Nat.mod_mod]
          have hadd : (u + v * (p - s)) + v * s = u + v * p := by
            have : v * (p - s) + v * s = v * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hs_lt)]
            omega
          have hmod_sum : ((u + v * (p - s)) % p + u % p) % p = u % p := by
            calc ((u + v * (p - s)) % p + u % p) % p = ((u + v * (p - s)) % p + (v * s) % p) % p := by rw [hvs]
              _ = ((u + v * (p - s)) + v * s) % p := (Nat.add_mod _ _ _).symm
              _ = (u + v * p) % p := by rw [hadd]
              _ = u % p := Nat.add_mul_mod_self_right u v p
          have hlt1 := Nat.mod_lt (u + v * (p - s)) (by omega : 0 < p)
          have hlt2 := Nat.mod_lt u (by omega : 0 < p)
          by_cases hsum : (u + v * (p - s)) % p + u % p < p
          · rw [Nat.mod_eq_of_lt hsum] at hmod_sum; omega
          · have hsub : (u + v * (p - s)) % p + u % p - p < p := by omega
            have hrem : ((u + v * (p - s)) % p + u % p) % p = (u + v * (p - s)) % p + u % p - p := by
              calc ((u + v * (p - s)) % p + u % p) % p = (((u + v * (p - s)) % p + u % p - p) + p) % p := by
                    congr 1; omega
                _ = ((u + v * (p - s)) % p + u % p - p) % p := Nat.add_mod_right _ _
                _ = (u + v * (p - s)) % p + u % p - p := Nat.mod_eq_of_lt hsub
            rw [hrem] at hmod_sum; omega
        by_cases hs1 : IsQR p s1
        · refine ⟨(0, 1, (p - s1) % p), ⟨by dsimp; omega, by dsimp; omega, Nat.mod_lt _ (by omega), Or.inr (Or.inl (by dsimp; omega))⟩,
            Or.inr (Or.inr (Or.inr ⟨s1, Nat.mod_lt _ (by omega), hs1, Or.inl rfl⟩)), ?_⟩
          simpa using hhelper b c cinv hb hcinv
        · by_cases hs2 : IsQR p s2
          · refine ⟨(1, (p - s2) % p, 0), ⟨by dsimp; omega, Nat.mod_lt _ (by omega), by dsimp; omega, Or.inl (by dsimp; omega)⟩,
              Or.inr (Or.inr (Or.inr ⟨s2, Nat.mod_lt _ (by omega), hs2, Or.inr (Or.inr rfl)⟩)), ?_⟩
            simpa using hhelper a b binv ha hbinv
          · -- BOTH `s1 = b*c⁻¹` AND `s2 = a*b⁻¹` are QNRs ⇒ `s3 = a*c⁻¹ ≡ s2 * s1 ∈ QR`!!
            have hbinv_nz : binv % p ≠ 0 := by
              intro hz; have : (b * binv) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
              omega
            have hcinv_nz : cinv % p ≠ 0 := by
              intro hz; have : (c * cinv) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
              omega
            have hs1_nz : s1 % p ≠ 0 := by
              dsimp only [s1]; rw [Nat.mod_mod]; exact mul_mod_ne_zero_of_prime hp hb hcinv_nz
            have hs2_nz : s2 % p ≠ 0 := by
              dsimp only [s2]; rw [Nat.mod_mod]; exact mul_mod_ne_zero_of_prime hp ha hbinv_nz
            have hprodQR : IsQR p (s2 * s1) := qnr_mul_qnr_is_qr hp hodd hs2_nz hs1_nz hs2 hs1
            have hprod_eq : (s2 * s1) % p = s3 % p := by
              dsimp only [s1, s2, s3]
              rw [Nat.mod_mod]
              calc (((a * binv) % p) * ((b * cinv) % p)) % p = ((a * binv) * (b * cinv)) % p := (Nat.mul_mod _ _ _).symm
                _ = ((b * binv) * (a * cinv)) % p := by congr 1; grind
                _ = (((b * binv) % p) * ((a * cinv) % p)) % p := Nat.mul_mod _ _ _
                _ = (1 * ((a * cinv) % p)) % p := by rw [hbinv]
                _ = (a * cinv) % p := by rw [Nat.one_mul, Nat.mod_mod]
            have hs3 : IsQR p s3 := isQR_of_mod_eq hprodQR hprod_eq
            refine ⟨(1, 0, (p - s3) % p), ⟨by dsimp; omega, by dsimp; omega, Nat.mod_lt _ (by omega), Or.inl (by dsimp; omega)⟩,
              Or.inr (Or.inr (Or.inr ⟨s3, Nat.mod_lt _ (by omega), hs3, Or.inr (Or.inl rfl)⟩)), ?_⟩
            have := hhelper a c cinv ha hcinv
            simpa [Nat.add_zero] using this

/-! ## Section 3: Universal All-Prime Affine Cone & Two-Apex Cone Blocking Theorems -/

/-- Projective collinearity / projective proportionality modulo `p`. -/
def ProjEq (p : Nat) (u v : Nat × Nat × Nat) : Prop :=
  ∃ lam : Nat, lam % p ≠ 0 ∧
    (lam * u.1) % p = v.1 % p ∧ (lam * u.2.1) % p = v.2.1 % p ∧ (lam * u.2.2) % p = v.2.2 % p

/-- Affine cone with apex `P` and projective direction set `T ⊆ PG(2, p)`:
    `C(P, T) = {P} ∪ {P + lam * v (mod p) : lam % p ≠ 0, v ∈ T}`. -/
def InCone (p : Nat) (P : Nat × Nat × Nat) (T : Nat × Nat × Nat → Prop) (x : Nat × Nat × Nat) : Prop :=
  (x.1 % p = P.1 % p ∧ x.2.1 % p = P.2.1 % p ∧ x.2.2 % p = P.2.2 % p) ∨
  ∃ v : Nat × Nat × Nat, T v ∧ ∃ lam : Nat, lam % p ≠ 0 ∧
    x.1 % p = (P.1 + lam * v.1) % p ∧
    x.2.1 % p = (P.2.1 + lam * v.2.1) % p ∧
    x.2.2 % p = (P.2.2 + lam * v.2.2) % p

/-- Core linear-algebra lemma modulo any prime `p`:
    If `p0, d` span the projective line `n · x ≡ 0 (mod p)` (`n = p0 × d ≠ 0`, i.e., `L = {p0 + t*d}`
    avoids the origin `0`), and `v` lies in `span(p0, d)` (`v = α * p0 + β * d (mod p)`) without
    being proportional to `d`, then `L` hits `C(0, {v})`! -/
private theorem line_hits_cone_of_span {p : Nat} (hp : IsPrime p)
    (P p0 d v : Nat × Nat × Nat) (T : Nat × Nat × Nat → Prop) (hv : T v)
    (α β : Nat) (hα : α % p ≠ 0)
    (h1 : (α * p0.1 + β * d.1) % p = (α * P.1 + v.1) % p)
    (h2 : (α * p0.2.1 + β * d.2.1) % p = (α * P.2.1 + v.2.1) % p)
    (h3 : (α * p0.2.2 + β * d.2.2) % p = (α * P.2.2 + v.2.2) % p) :
    ∃ t : Nat, t < p ∧
      InCone p P T ((p0.1 + t * d.1) % p, (p0.2.1 + t * d.2.1) % p, (p0.2.2 + t * d.2.2) % p) := by
  have hp2 := hp.two_le
  obtain ⟨αinv, hαinv_lt, hαinv⟩ := mod_inv_of_prime hp hα
  have hαinv_nz : αinv % p ≠ 0 := by
    intro hz; have : (α * αinv) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
    omega
  let t := (αinv * β) % p
  refine ⟨t, Nat.mod_lt _ (by omega), Or.inr ⟨v, hv, αinv, hαinv_nz, ?_, ?_, ?_⟩⟩
  all_goals
    have hcoord : ∀ a b c q : Nat, (α * a + β * b) % p = (α * c + q) % p →
        ((a + t * b) % p) % p = (c + αinv * q) % p := by
      intro a b c q hEq
      rw [Nat.mod_mod]
      have hmul : (αinv * (α * a + β * b)) % p = (αinv * (α * c + q)) % p := by
        rw [Nat.mul_mod, hEq, ← Nat.mul_mod]
      have hL : (αinv * (α * a + β * b)) % p = (a + t * b) % p := by
        calc (αinv * (α * a + β * b)) % p = ((α * αinv) * a + (αinv * β) * b) % p := by congr 1; grind
          _ = (((α * αinv) * a) % p + ((αinv * β) * b) % p) % p := Nat.add_mod _ _ _
          _ = ((((α * αinv) % p) * (a % p)) % p + (((αinv * β) % p) * (b % p)) % p) % p := by
                rw [Nat.mul_mod (α * αinv), Nat.mul_mod (αinv * β)]
          _ = (a % p + (t * b) % p) % p := by
                rw [hαinv, Nat.one_mul, Nat.mod_mod]
                congr 2; rw [Nat.mul_mod t b p]; dsimp only [t]; rw [Nat.mod_mod]
          _ = (a + t * b) % p := (Nat.add_mod a (t * b) p).symm
      have hR : (αinv * (α * c + q)) % p = (c + αinv * q) % p := by
        calc (αinv * (α * c + q)) % p = ((α * αinv) * c + αinv * q) % p := by congr 1; grind
          _ = (((α * αinv) * c) % p + (αinv * q) % p) % p := Nat.add_mod _ _ _
          _ = ((((α * αinv) % p) * (c % p)) % p + (αinv * q) % p) % p := by rw [Nat.mul_mod (α * αinv)]
          _ = (c % p + (αinv * q) % p) % p := by rw [hαinv, Nat.one_mul, Nat.mod_mod]
          _ = (c + αinv * q) % p := (Nat.add_mod c (αinv * q) p).symm
      rw [← hL, ← hR]; exact hmul
  · exact hcoord p0.1 d.1 P.1 v.1 h1
  · exact hcoord p0.2.1 d.2.1 P.2.1 v.2.1 h2
  · exact hcoord p0.2.2 d.2.2 P.2.2 v.2.2 h3

/-- Abstract projective line `span(u, d)` in `PG(2, p)`: every vector `v` in `span(u, d)` satisfies
    `v ≡ α * u + β * d (mod p)` for some `α, β < p`. -/
def InProjSpan (p : Nat) (u d v : Nat × Nat × Nat) : Prop :=
  ∃ α β : Nat,
    v.1 % p = (α * u.1 + β * d.1) % p ∧
    v.2.1 % p = (α * u.2.1 + β * d.2.1) % p ∧
    v.2.2 % p = (α * u.2.2 + β * d.2.2) % p

/-- **UNIVERSAL ALL-PRIME SINGLE-APEX 2-BLOCKER CONE THEOREM (ZERO MATHLIB):**
    For EVERY prime `p`, if `T2 ⊆ PG(2, p)` hits every 2D projective span `span(u, d)` in at least
    TWO projectively distinct points (`IsPG2Point p v1`, `IsPG2Point p v2`, `¬ ProjEq p v1 v2`),
    then the affine cone `C(0, T2)` blocks EVERY affine line `L = {p0 + t * d}` in `AG(3, p)`! -/
theorem single_cone_of_2blocker_blocks_all_affine_lines {p : Nat} (hp : IsPrime p)
    (T2 : Nat × Nat × Nat → Prop)
    (hT2 : ∀ u d : Nat × Nat × Nat,
      (¬ ∃ t : Nat, (u.1 + t * d.1) % p = 0 ∧ (u.2.1 + t * d.2.1) % p = 0 ∧ (u.2.2 + t * d.2.2) % p = 0) →
      ∃ v1 v2, IsPG2Point p v1 ∧ IsPG2Point p v2 ∧ T2 v1 ∧ T2 v2 ∧
        InProjSpan p u d v1 ∧ InProjSpan p u d v2 ∧ ¬ ProjEq p v1 v2) :
    ∀ p0 d : Nat × Nat × Nat,
      ∃ t : Nat, t < p ∧
        InCone p (0, 0, 0) T2 ((p0.1 + t * d.1) % p, (p0.2.1 + t * d.2.1) % p, (p0.2.2 + t * d.2.2) % p) := by
  intro p0 d
  have hp_pos : 0 < p := by have := hp.two_le; omega
  by_cases h0 : ∃ t : Nat, (p0.1 + t * d.1) % p = 0 ∧ (p0.2.1 + t * d.2.1) % p = 0 ∧ (p0.2.2 + t * d.2.2) % p = 0
  · obtain ⟨t, ht1, ht2, ht3⟩ := h0
    refine ⟨t % p, Nat.mod_lt _ hp_pos, Or.inl ?_⟩
    have hmod : ∀ a b : Nat, (a + (t % p) * b) % p = (a + t * b) % p := by
      intro a b
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    simp only [Nat.zero_mod, hmod, ht1, ht2, ht3, and_self]
  · obtain ⟨v1, v2, hpg1, hpg2, hv1, hv2, hsp1, hsp2, hneq⟩ := hT2 p0 d h0
    obtain ⟨α1, β1, h11, h12, h13⟩ := hsp1
    obtain ⟨α2, β2, h21, h22, h23⟩ := hsp2
    by_cases hα1 : α1 % p ≠ 0
    · exact line_hits_cone_of_span hp (0, 0, 0) p0 d v1 T2 hv1 α1 β1 hα1
        (by simp [← h11]) (by simp [← h12]) (by simp [← h13])
    · by_cases hα2 : α2 % p ≠ 0
      · exact line_hits_cone_of_span hp (0, 0, 0) p0 d v2 T2 hv2 α2 β2 hα2
          (by simp [← h21]) (by simp [← h22]) (by simp [← h23])
      · have ha1 : α1 % p = 0 := Classical.byContradiction hα1
        have ha2 : α2 % p = 0 := Classical.byContradiction hα2
        have hzero_mul : ∀ a b c : Nat, a % p = 0 → (a * b + c) % p = c % p := by
          intro a b c ha; rw [Nat.add_mod, Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
        rw [hzero_mul α1 p0.1 (β1 * d.1) ha1] at h11
        rw [hzero_mul α1 p0.2.1 (β1 * d.2.1) ha1] at h12
        rw [hzero_mul α1 p0.2.2 (β1 * d.2.2) ha1] at h13
        rw [hzero_mul α2 p0.1 (β2 * d.1) ha2] at h21
        rw [hzero_mul α2 p0.2.1 (β2 * d.2.1) ha2] at h22
        rw [hzero_mul α2 p0.2.2 (β2 * d.2.2) ha2] at h23
        have hβ1 : β1 % p ≠ 0 := by
          intro hz
          have h01 : v1.1 = 0 := by rw [← Nat.mod_eq_of_lt hpg1.1, h11, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
          have h02 : v1.2.1 = 0 := by rw [← Nat.mod_eq_of_lt hpg1.2.1, h12, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
          have h03 : v1.2.2 = 0 := by rw [← Nat.mod_eq_of_lt hpg1.2.2.1, h13, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
          rcases hpg1.2.2.2 with h | h | h <;> exact h (by assumption)
        have hβ2 : β2 % p ≠ 0 := by
          intro hz
          have h01 : v2.1 = 0 := by rw [← Nat.mod_eq_of_lt hpg2.1, h21, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
          have h02 : v2.2.1 = 0 := by rw [← Nat.mod_eq_of_lt hpg2.2.1, h22, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
          have h03 : v2.2.2 = 0 := by rw [← Nat.mod_eq_of_lt hpg2.2.2.1, h23, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
          rcases hpg2.2.2.2 with h | h | h <;> exact h (by assumption)
        obtain ⟨β1inv, _, hβ1inv⟩ := mod_inv_of_prime hp hβ1
        have hβ1inv_nz : β1inv % p ≠ 0 := by
          intro hz; have : (β1 * β1inv) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
          have := hp.two_le; omega
        let lam := (β2 * β1inv) % p
        have hlam_nz : lam % p ≠ 0 := by
          dsimp only [lam]; rw [Nat.mod_mod]; exact mul_mod_ne_zero_of_prime hp hβ2 hβ1inv_nz
        have hscale : ∀ x y z : Nat, x % p = (β1 * z) % p → y % p = (β2 * z) % p → (lam * x) % p = y % p := by
          intro x y z hx hy
          calc (lam * x) % p = ((lam % p) * (x % p)) % p := Nat.mul_mod lam x p
            _ = (((β2 * β1inv) % p) * ((β1 * z) % p)) % p := by dsimp only [lam]; rw [Nat.mod_mod, hx]
            _ = ((β2 * β1inv) * (β1 * z)) % p := (Nat.mul_mod _ _ _).symm
            _ = ((β1 * β1inv) * (β2 * z)) % p := by congr 1; grind
            _ = (((β1 * β1inv) % p) * ((β2 * z) % p)) % p := Nat.mul_mod _ _ _
            _ = (1 * ((β2 * z) % p)) % p := by rw [hβ1inv]
            _ = (β2 * z) % p := by rw [Nat.one_mul, Nat.mod_mod]
            _ = y % p := hy.symm
        exact False.elim (hneq ⟨lam, hlam_nz, hscale v1.1 v2.1 d.1 h11 h21,
          hscale v1.2.1 v2.2.1 d.2.1 h12 h22, hscale v1.2.2 v2.2.2 d.2.2 h13 h23⟩)

/-- **UNIVERSAL ALL-PRIME TWO-APEX CONE BLOCKING THEOREM (ZERO MATHLIB):**
    For EVERY prime `p`, ANY apex `P ∈ AG(3, p)`, and ANY two projectively disjoint 1-fold
    projective blocking sets `T1, T2 ⊆ PG(2, p)` (`∀ v1 v2, T1 v1 → T2 v2 → ¬ ProjEq p v1 v2`),
    the **Two-Apex Cone** `C(0, T1) ∪ C(P, T2)` blocks **EVERY affine line** `L = {p0 + t * d}` in `AG(3, p)`! -/
theorem two_apex_cone_blocks_all_affine_lines {p : Nat} (hp : IsPrime p)
    (P : Nat × Nat × Nat) (T1 T2 : Nat × Nat × Nat → Prop)
    (hT1 : ∀ u d : Nat × Nat × Nat,
      (¬ ∃ t : Nat, (u.1 + t * d.1) % p = 0 ∧ (u.2.1 + t * d.2.1) % p = 0 ∧ (u.2.2 + t * d.2.2) % p = 0) →
      ∃ v, IsPG2Point p v ∧ T1 v ∧ InProjSpan p u d v)
    (hT2 : ∀ u d : Nat × Nat × Nat,
      (¬ ∃ t : Nat, (u.1 + t * d.1) % p = 0 ∧ (u.2.1 + t * d.2.1) % p = 0 ∧ (u.2.2 + t * d.2.2) % p = 0) →
      ∃ v, IsPG2Point p v ∧ T2 v ∧ InProjSpan p u d v)
    (hDisj : ∀ v1 v2, T1 v1 → T2 v2 → ¬ ProjEq p v1 v2) :
    ∀ p0 d : Nat × Nat × Nat,
      ∃ t : Nat, t < p ∧
        (InCone p (0, 0, 0) T1 ((p0.1 + t * d.1) % p, (p0.2.1 + t * d.2.1) % p, (p0.2.2 + t * d.2.2) % p) ∨
         InCone p P T2 ((p0.1 + t * d.1) % p, (p0.2.1 + t * d.2.1) % p, (p0.2.2 + t * d.2.2) % p)) := by
  intro p0 d
  have hp_pos : 0 < p := by have := hp.two_le; omega
  let uP : Nat × Nat × Nat := ((p0.1 + p - P.1 % p) % p, (p0.2.1 + p - P.2.1 % p) % p, (p0.2.2 + p - P.2.2 % p) % p)
  have huP_add : ∀ a b : Nat, ((a + p - b % p) % p + b) % p = a % p := by
    intro a b
    have hb : b % p < p := Nat.mod_lt b hp_pos
    calc ((a + p - b % p) % p + b) % p = ((a + p - b % p) % p % p + b % p) % p := Nat.add_mod _ _ _
      _ = ((a + p - b % p) % p + (b % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = ((a + p - b % p) + b % p) % p := (Nat.add_mod (a + p - b % p) (b % p) p).symm
      _ = (a + p) % p := by congr 1; omega
      _ = a % p := Nat.add_mod_right a p
  by_cases h0 : ∃ t : Nat, (p0.1 + t * d.1) % p = 0 ∧ (p0.2.1 + t * d.2.1) % p = 0 ∧ (p0.2.2 + t * d.2.2) % p = 0
  · obtain ⟨t, ht1, ht2, ht3⟩ := h0
    refine ⟨t % p, Nat.mod_lt _ hp_pos, Or.inl (Or.inl ?_)⟩
    have hmod : ∀ a b : Nat, (a + (t % p) * b) % p = (a + t * b) % p := by
      intro a b; rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    simp only [Nat.zero_mod, hmod, ht1, ht2, ht3, and_self]
  · by_cases hP : ∃ t : Nat, (uP.1 + t * d.1) % p = 0 ∧ (uP.2.1 + t * d.2.1) % p = 0 ∧ (uP.2.2 + t * d.2.2) % p = 0
    · obtain ⟨t, ht1, ht2, ht3⟩ := hP
      refine ⟨t % p, Nat.mod_lt _ hp_pos, Or.inr (Or.inl ?_)⟩
      have hshift : ∀ a b c : Nat, ((a + p - b % p) % p + t * c) % p = 0 → ((a + (t % p) * c) % p) % p = b % p := by
        intro a b c hzero
        rw [Nat.mod_mod]
        have hm : (a + (t % p) * c) % p = (a + t * c) % p := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hm]
        calc (a + t * c) % p = (a % p + (t * c) % p) % p := Nat.add_mod _ _ _
          _ = (((a + p - b % p) % p + b) % p + (t * c) % p) % p := by rw [← huP_add a b]
          _ = (((a + p - b % p) % p + b) + t * c) % p := (Nat.add_mod _ _ _).symm
          _ = (((a + p - b % p) % p + t * c) + b) % p := by congr 1; omega
          _ = ((((a + p - b % p) % p + t * c) % p) + b % p) % p := Nat.add_mod _ _ _
          _ = (0 + b % p) % p := by rw [hzero]
          _ = b % p := by rw [Nat.zero_add, Nat.mod_mod]
      exact ⟨hshift p0.1 P.1 d.1 ht1, hshift p0.2.1 P.2.1 d.2.1 ht2, hshift p0.2.2 P.2.2 d.2.2 ht3⟩
    · obtain ⟨v1, hpg1, hv1, α1, β1, h11, h12, h13⟩ := hT1 p0 d h0
      by_cases hα1 : α1 % p ≠ 0
      · obtain ⟨t, ht, hc⟩ := line_hits_cone_of_span hp (0, 0, 0) p0 d v1 T1 hv1 α1 β1 hα1
          (by simp [← h11]) (by simp [← h12]) (by simp [← h13])
        exact ⟨t, ht, Or.inl hc⟩
      · obtain ⟨v2, hpg2, hv2, α2, β2, h21, h22, h23⟩ := hT2 uP d hP
        by_cases hα2 : α2 % p ≠ 0
        · have hconv : ∀ a b c q : Nat,
              q % p = (α2 * ((a + p - b % p) % p) + β2 * c) % p →
              (α2 * a + β2 * c) % p = (α2 * b + q) % p := by
            intro a b c q hq
            symm
            calc (α2 * b + q) % p = ((α2 * b) % p + q % p) % p := Nat.add_mod _ _ _
              _ = ((α2 * b) % p + (α2 * ((a + p - b % p) % p) + β2 * c) % p) % p := by rw [hq]
              _ = (α2 * b + (α2 * ((a + p - b % p) % p) + β2 * c)) % p := (Nat.add_mod _ _ _).symm
              _ = (α2 * (((a + p - b % p) % p) + b) + β2 * c) % p := by congr 1; grind
              _ = ((α2 * (((a + p - b % p) % p) + b)) % p + (β2 * c) % p) % p := Nat.add_mod _ _ _
              _ = ((α2 % p * ((((a + p - b % p) % p) + b) % p)) % p + (β2 * c) % p) % p := by rw [Nat.mul_mod α2]
              _ = ((α2 % p * (a % p)) % p + (β2 * c) % p) % p := by rw [huP_add a b]
              _ = ((α2 * a) % p + (β2 * c) % p) % p := by rw [← Nat.mul_mod]
              _ = (α2 * a + β2 * c) % p := (Nat.add_mod _ _ _).symm
          obtain ⟨t, ht, hc⟩ := line_hits_cone_of_span hp P p0 d v2 T2 hv2 α2 β2 hα2
            (hconv p0.1 P.1 d.1 v2.1 h21) (hconv p0.2.1 P.2.1 d.2.1 v2.2.1 h22) (hconv p0.2.2 P.2.2 d.2.2 v2.2.2 h23)
          exact ⟨t, ht, Or.inr hc⟩
        · -- Both `α1 % p = 0` and `α2 % p = 0` => `v1` and `v2` are both proportional to `d` => `ProjEq p v1 v2`, contradicting `hDisj`!
          have ha1 : α1 % p = 0 := Classical.byContradiction hα1
          have ha2 : α2 % p = 0 := Classical.byContradiction hα2
          have hzero_mul : ∀ a b c : Nat, a % p = 0 → (a * b + c) % p = c % p := by
            intro a b c ha; rw [Nat.add_mod, Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
          rw [hzero_mul α1 p0.1 (β1 * d.1) ha1] at h11
          rw [hzero_mul α1 p0.2.1 (β1 * d.2.1) ha1] at h12
          rw [hzero_mul α1 p0.2.2 (β1 * d.2.2) ha1] at h13
          rw [hzero_mul α2 uP.1 (β2 * d.1) ha2] at h21
          rw [hzero_mul α2 uP.2.1 (β2 * d.2.1) ha2] at h22
          rw [hzero_mul α2 uP.2.2 (β2 * d.2.2) ha2] at h23
          have hβ1 : β1 % p ≠ 0 := by
            intro hz
            have h01 : v1.1 = 0 := by rw [← Nat.mod_eq_of_lt hpg1.1, h11, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
            have h02 : v1.2.1 = 0 := by rw [← Nat.mod_eq_of_lt hpg1.2.1, h12, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
            have h03 : v1.2.2 = 0 := by rw [← Nat.mod_eq_of_lt hpg1.2.2.1, h13, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
            rcases hpg1.2.2.2 with h | h | h <;> exact h (by assumption)
          have hβ2 : β2 % p ≠ 0 := by
            intro hz
            have h01 : v2.1 = 0 := by rw [← Nat.mod_eq_of_lt hpg2.1, h21, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
            have h02 : v2.2.1 = 0 := by rw [← Nat.mod_eq_of_lt hpg2.2.1, h22, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
            have h03 : v2.2.2 = 0 := by rw [← Nat.mod_eq_of_lt hpg2.2.2.1, h23, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
            rcases hpg2.2.2.2 with h | h | h <;> exact h (by assumption)
          obtain ⟨β1inv, _, hβ1inv⟩ := mod_inv_of_prime hp hβ1
          have hβ1inv_nz : β1inv % p ≠ 0 := by
            intro hz; have : (β1 * β1inv) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
            have := hp.two_le; omega
          let lam := (β2 * β1inv) % p
          have hlam_nz : lam % p ≠ 0 := by
            dsimp only [lam]; rw [Nat.mod_mod]; exact mul_mod_ne_zero_of_prime hp hβ2 hβ1inv_nz
          have hscale : ∀ x y z : Nat, x % p = (β1 * z) % p → y % p = (β2 * z) % p → (lam * x) % p = y % p := by
            intro x y z hx hy
            calc (lam * x) % p = ((lam % p) * (x % p)) % p := Nat.mul_mod lam x p
              _ = (((β2 * β1inv) % p) * ((β1 * z) % p)) % p := by dsimp only [lam]; rw [Nat.mod_mod, hx]
              _ = ((β2 * β1inv) * (β1 * z)) % p := (Nat.mul_mod _ _ _).symm
              _ = ((β1 * β1inv) * (β2 * z)) % p := by congr 1; grind
              _ = (((β1 * β1inv) % p) * ((β2 * z) % p)) % p := Nat.mul_mod _ _ _
              _ = (1 * ((β2 * z) % p)) % p := by rw [hβ1inv]
              _ = (β2 * z) % p := by rw [Nat.one_mul, Nat.mod_mod]
              _ = y % p := hy.symm
          exact False.elim (hDisj v1 v2 hv1 hv2 ⟨lam, hlam_nz, hscale v1.1 v2.1 d.1 h11 h21,
            hscale v1.2.1 v2.2.1 d.2.1 h12 h22, hscale v1.2.2 v2.2.2 d.2.2 h13 h23⟩)

/-! ## Section 4: `AGL(3, 7)` Non-Isomorphism of `Elliptic(8)` vs `Torus(1,2,-1)` (Both `|A| = 228`)! -/

/-- Exact bridge from `countRangeFuel (fuel + 1)` to `((List.range len).map (· + lo) |>.filter f).length`
    whenever `len ≤ 2 ^ fuel`. -/
private theorem countRangeFuel_eq_filter (f : Nat → Bool) :
    ∀ (fuel lo len : Nat), len ≤ 2 ^ fuel →
      countRangeFuel (fuel + 1) lo len f = (((List.range len).map (· + lo)).filter f).length
  | _, _, 0, _ => by simp [countRangeFuel]
  | _, lo, 1, _ => by
      simp only [countRangeFuel, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, Nat.zero_add, List.filter_cons, List.filter_nil]
      cases f lo <;> rfl
  | 0, _, _ + 2, h => by simp at h
  | fuel + 1, lo, n + 2, h => by
      simp only [countRangeFuel]
      let half := (n + 2) / 2
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
      have h1 : half ≤ 2 ^ fuel := by omega
      have h2 : n + 2 - half ≤ 2 ^ fuel := by omega
      have ih1 := countRangeFuel_eq_filter f fuel lo half h1
      have ih2 := countRangeFuel_eq_filter f fuel (lo + half) (n + 2 - half) h2
      rw [ih1, ih2, ← List.length_append, ← List.filter_append]
      congr 2
      have hsplit : ∀ a b : Nat,
          (List.range (a + b)).map (· + lo) =
          (List.range a).map (· + lo) ++ (List.range b).map (· + (lo + a)) := by
        intro a b; induction b with
        | zero => simp
        | succ b ih =>
          rw [← Nat.add_assoc, List.range_succ, List.map_append, ih, @List.range_succ b, List.map_append, List.append_assoc]
          congr 2; simp only [List.map_cons, List.map_nil]; congr 1; omega
      have hsum : half + (n + 2 - half) = n + 2 := by omega
      rw [← hsplit half (n + 2 - half), hsum]

/-- Bijection invariance of `countRange 0 N` for any `N ≤ 32768 = 2 ^ 15`:
    if `φ, ψ` are inverse bijections on `[0, N)` pulling back `P` to `Q`, then `countRange 0 N Q = countRange 0 N P`! -/
theorem countRange_eq_of_bijection {N : Nat} (hN : N ≤ 32768)
    (P Q : Nat → Bool) (φ ψ : Nat → Nat)
    (hφ_lt : ∀ i < N, φ i < N) (hψ_lt : ∀ j < N, ψ j < N)
    (hψφ : ∀ i < N, ψ (φ i) = i) (hφψ : ∀ j < N, φ (ψ j) = j)
    (hPQ : ∀ i < N, P (φ i) = Q i) :
    countRange 0 N Q = countRange 0 N P := by
  have hQ_eq : countRange 0 N Q = ((List.range N).filter Q).length := by
    unfold countRange
    have h1 := countRangeFuel_eq_filter Q 15 0 N (Nat.le_trans hN (by decide))
    have hmap : (List.range N).map (· + 0) = List.range N := by simp
    rw [h1, hmap]
  have hP_eq : countRange 0 N P = ((List.range N).filter P).length := by
    unfold countRange
    have h1 := countRangeFuel_eq_filter P 15 0 N (Nat.le_trans hN (by decide))
    have hmap : (List.range N).map (· + 0) = List.range N := by simp
    rw [h1, hmap]
  rw [hQ_eq, hP_eq]
  have hdir : ∀ (A B : Nat → Bool) (f g : Nat → Nat),
      (∀ i < N, f i < N) → (∀ i < N, g (f i) = i) → (∀ i < N, B (f i) = A i) →
      ((List.range N).filter A).length ≤ ((List.range N).filter B).length := by
    intro A B f g hf hgf hBA
    let lA := (List.range N).filter A
    let lB := (List.range N).filter B
    have hndA : lA.Nodup := by
      have hfilt : ∀ (l : List Nat), l.Nodup → (l.filter A).Nodup := by
        intro l hnd; induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          cases A x
          · exact ih hnd.2
          · exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
      exact hfilt (List.range N) List.nodup_range
    have hnd_map : (lA.map f).Nodup := by
      have haux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < N) → (l.map f).Nodup := by
        intro l hnd hlt; induction l with
        | nil => exact List.nodup_nil
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun x hx => hlt x (List.Mem.tail a hx))⟩
          intro hm; obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm
          have ha := hlt a (List.Mem.head tl)
          have hx' := hlt x (List.Mem.tail a hx)
          have : x = a := by rw [← hgf x hx', ← hgf a ha, hfx]
          subst this; exact hnd.1 hx
      exact haux lA hndA (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
    have hsub : ∀ y ∈ lA.map f, y ∈ lB := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hxr, hxA⟩ := List.mem_filter.mp hx
      have hxlt := List.mem_range.mp hxr
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hf x hxlt), by rw [hBA x hxlt]; exact hxA⟩
    have hle := nodup_length_le_of_subset (lA.map f) lB hnd_map hsub
    simpa [lA] using hle
  have h1 := hdir Q P φ ψ hφ_lt hψφ hPQ
  have hQP : ∀ j < N, Q (ψ j) = P j := by
    intro j hj
    have := hPQ (ψ j) (hψ_lt j hj)
    rw [hφψ j hj] at this; exact this.symm
  have h2 := hdir P Q ψ φ hψ_lt hφψ hQP
  omega

/-- An invertible affine transformation `φ ∈ AGL(3, 7)` encoded explicitly by its forward bijection
    `φ : [0, 343) → [0, 343)`, inverse `ψ : [0, 343) → [0, 343)`, and the third row `(r0, r1, r2, c0)`
    of the inverse affine map determining the `z`-coordinate of `ψ(x, y, z)`. -/
structure AGL37 where
  φ : Nat → Nat
  ψ : Nat → Nat
  hφ_lt : ∀ i < 343, φ i < 343
  hψ_lt : ∀ j < 343, ψ j < 343
  hψφ : ∀ i < 343, ψ (φ i) = i
  hφψ : ∀ j < 343, φ (ψ j) = j
  r0 : Nat
  r1 : Nat
  r2 : Nat
  c0 : Nat
  hr0 : r0 < 7
  hr1 : r1 < 7
  hr2 : r2 < 7
  hc0 : c0 < 7
  hz_inv : ∀ j < 343, ψ j % 7 = (r0 * (j / 49) + r1 * ((j / 7) % 7) + r2 * (j % 7) + c0) % 7

/-- Canonical nonzero normalizer in `PG(2, 7)`. -/
def invMod7 (a : Nat) : Nat :=
  match a % 7 with
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

/-- **STRUCTURAL NON-UNIQUENESS OF `AG(3, 7)` MAX LINE-FREE SETS UNDER ALL OF `AGL(3, 7)` (PURE KERNEL):**
    Both `Elliptic(8)` (`|A| = 228`) and `Torus(1,2,-1)` (`|A| = 228`) block all `2,793` affine lines
    in `AG(3, 7)`, yet **NO** affine automorphism `g ∈ AGL(3, 7)` maps `Torus(1,2,-1)` onto `Elliptic(8)`!
    Proof: `g` maps the `18`-point plane `{z = 0} ∩ Torus` bijectively onto an affine plane
    `{a*x + b*y + c*z ≡ k (mod 7)} ∩ Elliptic`, whereas EVERY affine plane of `AG(3, 7)` meets
    `Elliptic(8)` in at least `26` points (`26 ≤ 18` contradiction)! -/
theorem ag3_7_elliptic_nonisomorphic_torus_agl37 (g : AGL37) :
    ¬ (∀ i < 343, elliptic7B (g.φ i / 49) ((g.φ i / 7) % 7) (g.φ i % 7) = torus7BTree.get i) := by
  intro hiso
  -- First show `(g.r0, g.r1, g.r2) ≠ (0, 0, 0)` since `ψ(φ(0)) % 7 = 0 ≠ 1 = ψ(φ(1)) % 7`!
  have hr_nz : g.r0 ≠ 0 ∨ g.r1 ≠ 0 ∨ g.r2 ≠ 0 := by
    apply Classical.byContradiction
    intro hzero
    have hr0 : g.r0 = 0 := by omega
    have hr1 : g.r1 = 0 := by omega
    have hr2 : g.r2 = 0 := by omega
    have h0 := g.hz_inv (g.φ 0) (g.hφ_lt 0 (by omega))
    have h1 := g.hz_inv (g.φ 1) (g.hφ_lt 1 (by omega))
    rw [g.hψφ 0 (by omega), hr0, hr1, hr2] at h0
    rw [g.hψφ 1 (by omega), hr0, hr1, hr2] at h1
    simp at h0 h1; omega
  -- Pick canonical scale `u = invMod7 (leading nonzero of r0, r1, r2)` so `(a, b, c)` is canonical!
  let u := if g.r0 ≠ 0 then invMod7 g.r0 else if g.r1 ≠ 0 then invMod7 g.r1 else invMod7 g.r2
  let a := (u * g.r0) % 7
  let b := (u * g.r1) % 7
  let c := (u * g.r2) % 7
  let k := (7 - (u * g.c0) % 7) % 7
  -- Algebraically verify `isCanonDir a b c = true` and `(r0*x + r1*y + r2*z + c0) % 7 == 0 ↔ (a*x + b*y + c*z) % 7 == k`!
  have hcanon : isCanonDir a b c = true := by
    have hchk : allRange 0 343 (fun ni =>
        let r0 := ni / 49; let r1 := (ni / 7) % 7; let r2 := ni % 7
        if r0 == 0 && r1 == 0 && r2 == 0 then true
        else
          let u := if r0 != 0 then invMod7 r0 else if r1 != 0 then invMod7 r1 else invMod7 r2
          isCanonDir ((u * r0) % 7) ((u * r1) % 7) ((u * r2) % 7)) = true := by decide
    have h1 := allRange_spec _ 0 343 (g.r0 * 49 + g.r1 * 7 + g.r2) hchk (Nat.zero_le _) (by have := g.hr0; have := g.hr1; have := g.hr2; omega)
    have hd0 : (g.r0 * 49 + g.r1 * 7 + g.r2) / 49 = g.r0 := by have := g.hr1; have := g.hr2; omega
    have hd1 : (g.r0 * 49 + g.r1 * 7 + g.r2) / 7 % 7 = g.r1 := by have := g.hr1; have := g.hr2; omega
    have hd2 : (g.r0 * 49 + g.r1 * 7 + g.r2) % 7 = g.r2 := by have := g.hr2; omega
    rw [hd0, hd1, hd2] at h1
    have hnotz : (g.r0 == 0 && g.r1 == 0 && g.r2 == 0) = false := by
      rcases hr_nz with h | h | h <;> simp [beq_iff_eq, h]
    simp only [hnotz, Bool.false_eq_true, ↓reduceIte] at h1
    have hu_eq : (if (g.r0 != 0) = true then invMod7 g.r0 else if (g.r1 != 0) = true then invMod7 g.r1 else invMod7 g.r2) = u := by
      dsimp only [u]; by_cases h0 : g.r0 = 0 <;> by_cases h1' : g.r1 = 0 <;> simp [h0, h1']
    rw [hu_eq] at h1; exact h1
  have hu_pos : 0 < u ∧ u < 7 := by
    dsimp only [u]
    have hinv_b : ∀ x < 7, 0 < x → 0 < invMod7 x ∧ invMod7 x < 7 := by decide
    split
    · rename_i h0; exact hinv_b g.r0 g.hr0 (by omega)
    · rename_i h0
      split
      · rename_i h1; exact hinv_b g.r1 g.hr1 (by omega)
      · rename_i h1; exact hinv_b g.r2 g.hr2 (by omega)
  have hplane_iff : ∀ x y z : Nat, x < 7 → y < 7 → z < 7 →
      ((g.r0 * x + g.r1 * y + g.r2 * z + g.c0) % 7 == 0) = ((a * x + b * y + c * z) % 7 == k) := by
    intro x y z _ _ _
    let S := g.r0 * x + g.r1 * y + g.r2 * z
    have huS : (a * x + b * y + c * z) % 7 = (u * S) % 7 := by
      dsimp only [a, b, c, S]
      have hterm : ∀ r t : Nat, (((u * r) % 7) * t) % 7 = (u * (r * t)) % 7 := by
        intro r t
        calc (((u * r) % 7) * t) % 7 = (((u * r) % 7) * (t % 7)) % 7 := by rw [Nat.mul_mod, Nat.mod_mod]
          _ = ((u * r) * t) % 7 := (Nat.mul_mod _ _ _).symm
          _ = (u * (r * t)) % 7 := by congr 1; grind
      calc ((u * g.r0 % 7) * x + (u * g.r1 % 7) * y + (u * g.r2 % 7) * z) % 7
          = ((((u * g.r0 % 7) * x + (u * g.r1 % 7) * y) % 7) + ((u * g.r2 % 7) * z) % 7) % 7 := Nat.add_mod _ _ _
        _ = ((((u * g.r0 % 7) * x) % 7 + ((u * g.r1 % 7) * y) % 7) % 7 + ((u * g.r2 % 7) * z) % 7) % 7 := by rw [Nat.add_mod ((u * g.r0 % 7) * x)]
        _ = (((u * (g.r0 * x)) % 7 + (u * (g.r1 * y)) % 7) % 7 + (u * (g.r2 * z)) % 7) % 7 := by rw [hterm, hterm, hterm]
        _ = ((u * (g.r0 * x) + u * (g.r1 * y)) % 7 + (u * (g.r2 * z)) % 7) % 7 := by rw [← Nat.add_mod (u * (g.r0 * x))]
        _ = (u * (g.r0 * x) + u * (g.r1 * y) + u * (g.r2 * z)) % 7 := (Nat.add_mod _ _ _).symm
        _ = (u * (g.r0 * x + g.r1 * y + g.r2 * z)) % 7 := by congr 1; grind
    have hmod_equiv : ∀ u0 < 7, ∀ s0 < 7, ∀ c0 < 7, 0 < u0 →
        ((s0 + c0) % 7 == 0) = ((u0 * s0) % 7 == (7 - (u0 * c0) % 7) % 7) := by decide
    have hSmod : (S + g.c0) % 7 = (S % 7 + g.c0) % 7 := by
      calc (S + g.c0) % 7 = (S % 7 + g.c0 % 7) % 7 := Nat.add_mod _ _ _
        _ = ((S % 7) % 7 + g.c0 % 7) % 7 := by rw [Nat.mod_mod]
        _ = (S % 7 + g.c0) % 7 := (Nat.add_mod (S % 7) g.c0 7).symm
    have huSmod : (u * S) % 7 = (u * (S % 7)) % 7 := by
      calc (u * S) % 7 = (u % 7 * (S % 7)) % 7 := Nat.mul_mod _ _ _
        _ = (u % 7 * ((S % 7) % 7)) % 7 := by rw [Nat.mod_mod]
        _ = (u * (S % 7)) % 7 := (Nat.mul_mod u (S % 7) 7).symm
    dsimp only [k]
    rw [huS, huSmod]
    change ((S + g.c0) % 7 == 0) = _
    rw [hSmod]
    exact hmod_equiv u hu_pos.2 (S % 7) (Nat.mod_lt _ (by omega)) g.c0 g.hc0 hu_pos.1
  -- From `ag3_7_plane_separation`, the affine plane `(a, b, c; k)` meets `Elliptic(8)` in `≥ 26` points!
  have hge26 : 26 ≤ countRange 0 343 (fun pi =>
      ((a * (pi / 49) + b * ((pi / 7) % 7) + c * (pi % 7)) % 7 == k) &&
      !elliptic7B (pi / 49) ((pi / 7) % 7) (pi % 7)) := by
    have ha_lt : a < 7 := Nat.mod_lt _ (by omega)
    have hb_lt : b < 7 := Nat.mod_lt _ (by omega)
    have hc_lt : c < 7 := Nat.mod_lt _ (by omega)
    have hk_lt : k < 7 := Nat.mod_lt _ (by omega)
    have hni := allRange_spec _ 0 343 (a * 49 + b * 7 + c) ag3_7_plane_separation.1 (Nat.zero_le _) (by omega)
    dsimp only at hni
    have hda : (a * 49 + b * 7 + c) / 49 = a := by omega
    have hdb : (a * 49 + b * 7 + c) / 7 % 7 = b := by omega
    have hdc : (a * 49 + b * 7 + c) % 7 = c := by omega
    rw [hda, hdb, hdc, hcanon] at hni
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hni
    have hk_ok := allRange_spec _ 0 7 k hni (Nat.zero_le _) hk_lt
    exact of_decide_eq_true hk_ok
  -- By `countRange_eq_of_bijection` applied to `g.φ, g.ψ`, this plane count equals `18`!
  have heq18 : countRange 0 343 (fun pi => (pi % 7 == 0) && !torus7BTree.get pi) =
      countRange 0 343 (fun pi =>
        ((a * (pi / 49) + b * ((pi / 7) % 7) + c * (pi % 7)) % 7 == k) &&
        !elliptic7B (pi / 49) ((pi / 7) % 7) (pi % 7)) := by
    refine countRange_eq_of_bijection (by omega) _ _ g.φ g.ψ g.hφ_lt g.hψ_lt g.hψφ g.hφψ ?_
    intro i hi
    have hfi := g.hφ_lt i hi
    have h1 := g.hz_inv (g.φ i) hfi
    rw [g.hψφ i hi] at h1
    have h2 := hplane_iff (g.φ i / 49) ((g.φ i / 7) % 7) (g.φ i % 7) (by omega) (by omega) (by omega)
    rw [← h1] at h2
    rw [← h2, hiso i hi]
  have h18 := ag3_7_plane_separation.2
  omega

/-! ## Section 5: Master Bundled Pillar 3 Crown Theorem (`AG(3, 7/11/13)` & `PG(2, 13)`) -/

/-- **Pillar 3 Master Bundled Witness Summary (`R367 / M17`, 100% Pure Kernel `0 native_decide`):**
    Certifies simultaneously:
    1. `AG(3, 7)`: both `Elliptic(8)` (`|A| = 228`) and `Torus(1,2,-1)` (`|A| = 228`) block ALL
       `2,793` affine lines, yet are non-isomorphic under ALL of `AGL(3, 7)` (`≥ 26` vs `18` plane invariant).
    2. `AG(3, 11)`: `QuadScale × S_3` witness of exact size `|A| = 1,020` (matching `go6602`!)
       with verified 3-generator invariance and complete `29 × 25 = 725` orbit-line blocking cover.
    3. `AG(3, 13)`: `Idx6Scale × Cyc3` witness of exact size `|A| = 1,744` with verified
       2-generator invariance and complete `63 × 85 = 5,355` orbit-line blocking cover.
    4. `PG(2, 13)`: duplicate-free `38`-point non-trivial 2-fold blocking set (`38 < 3·13 = 39`),
       yielding a single-apex affine cone of size `13^3 - 1 - 12·38 = 1,740` in `AG(3, 13)`. -/
theorem m17_ag3_and_pg2_master_summary :
    countRange 0 343 (fun i => !elliptic7B (i / 49) ((i / 7) % 7) (i % 7)) = 228 ∧
    countRange 0 343 (fun i => !torus7BTree.get i) = 228 ∧
    checkAllLines7 elliptic7B = true ∧
    checkAllLines7 torus7B = true ∧
    checkAllPlanes7Min26 = true ∧
    countRange 0 343 (fun pi => (pi % 7 == 0) && !torus7BTree.get pi) = 18 ∧
    countRange 0 1331 (fun i => !b11Tree.get i) = 1020 ∧
    checkB11Invariance = true ∧ checkB11OrbitLines = true ∧ checkOrbitCover11 = true ∧
    countRange 0 2197 (fun i => !b13Tree.get i) = 1744 ∧
    checkB13Invariance = true ∧ checkB13OrbitLines = true ∧ checkOrbitCover13 = true ∧
    pg2_13_T2_38.length = 38 ∧ checkPG2_13_2Blocker = true ∧
    13 ^ 3 - 1 - 12 * pg2_13_T2_38.length = 1740 :=
  ⟨ag3_witness_cards.1, ag3_witness_cards.2.1,
   ag3_7_both_block_all_lines.1, ag3_7_both_block_all_lines.2,
   ag3_7_plane_separation.1, ag3_7_plane_separation.2,
   ag3_witness_cards.2.2.1,
   ag3_11_1020_pure_kernel_cert.1, ag3_11_1020_pure_kernel_cert.2.1, ag3_11_1020_pure_kernel_cert.2.2,
   ag3_witness_cards.2.2.2.1,
   ag3_13_1744_pure_kernel_cert.1, ag3_13_1744_pure_kernel_cert.2.1, ag3_13_1744_pure_kernel_cert.2.2,
   ag3_witness_cards.2.2.2.2, pg2_13_38_2blocker_valid,
   by rw [ag3_witness_cards.2.2.2.2]⟩

end Wave8Crowns.AG3Geometry

