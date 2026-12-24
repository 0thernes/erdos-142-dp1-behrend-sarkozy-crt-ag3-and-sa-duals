/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Pillar 4 (R368 / B23): Universal All-k, All-Prime, All-Dimension Sherali-Adams vs.
Lasserre-1 Strict Hierarchy & Constant-Density Integrality-Gap Barrier on F_p^d
and 2-(N, k, lambda) Hypergraphs.

Zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms.

Main machine-checked theorems:
  1. Exact Basic LP (SA_1) primal + dual value:
       SA_1(H) = ((k - 1) / k) * N.
  2. Exact Level-2 Sherali-Adams (SA_2) primal + dual value (all N > k >= 3):
       SA_2(H) = ((k - 1)^2 / (k^2 - k + 1)) * N.
  3. Exact Degree-2 Lasserre / SOS (Lasserre_1) primal PSD moment matrix + SOS dual value:
       Lasserre_1(H) = ((k - 2) / (k - 1)) * N + 1 / (k - 1).
  4. Universal Numerator-1 Gap Identity:
       (k - 1)^2 / (k^2 - k + 1) - (k - 2) / (k - 1) = 1 / ((k - 1)(k^2 - k + 1)) > 0.
  5. Strict Three-Level Separation (for all k >= 3 and N > k^2 - k + 1):
       Lasserre_1(H) < SA_2(H) < SA_1(H).
  6. Constant-Density Integrality-Gap Barrier:
       Both SA_2 / N = (k-1)^2/(k^2-k+1) and Lasserre_1 / N > (k-2)/(k-1) remain
       strictly bounded away from 0 as N = p^d -> infinity.
  7. Concrete F_3^2 (5 < 36/7 < 6), F_5^2 (r_4 <= 13 < 17 < 225/13 < 75/4),
     F_7^2 (37 < 112/3 < 196/5), and all-prime p >= 5 strict gap on F_p^2 (p-1)-AP.
-/

import Wave8Crowns.ExactRat

namespace Wave8Crowns.SheraliAdamsLasserre

open Wave8Crowns
open Wave8Crowns.QRat

/-! ## Section 1: Exact Rational Finite Summation & Cauchy-Schwarz Helpers -/

def sumList {α : Type} (l : List α) (f : α → QRat) : QRat :=
  l.foldl (fun acc x => acc + f x) QRat.zero

def sumFin {N : Nat} (f : Fin N → QRat) : QRat :=
  sumList (List.finRange N) f

private theorem qrat_add_mul_eqv (a b c : QRat) : (a + b) * c ≈q a * c + b * c :=
  eqv_trans (mul_comm_eqv (a + b) c)
    (eqv_trans (mul_add_eqv c a b) (eqv_add_congr (mul_comm_eqv c a) (mul_comm_eqv c b)))

private theorem qrat_mul_nonneg {a b : QRat} (ha : QRat.zero ≤ a) (hb : QRat.zero ≤ b) :
    QRat.zero ≤ a * b := by
  have hz : QRat.zero ≈q a * QRat.zero := by
    unfold QRat.eqv; change 0 * ((a.den * 1 : Nat) : Int) = (a.num * 0) * 1; grind
  exact le_of_eqv_left hz (mul_le_mul_of_nonneg_left ha hb)

private theorem qrat_le_of_nat_mul_le {a b : QRat} {c : Nat} (hc : 0 < c)
    (h : QRat.ofNat c * a ≤ QRat.ofNat c * b) : a ≤ b := by
  change ((c : Int) * a.num) * ((1 * b.den : Nat) : Int) ≤
         ((c : Int) * b.num) * ((1 * a.den : Nat) : Int) at h
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  simp only [Nat.one_mul] at h
  have hcI : (0 : Int) < (c : Int) := by omega
  have h2 : (a.num * (b.den : Int)) * (c : Int) ≤ (b.num * (a.den : Int)) * (c : Int) := by grind
  exact Int.le_of_mul_le_mul_right h2 hcI

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → QRat) (init : QRat) :
    l.foldl (fun acc x => acc + f x) init ≈q init + l.foldl (fun acc x => acc + f x) QRat.zero := by
  induction l generalizing init with
  | nil =>
    simp only [List.foldl]
    exact eqv_symm (add_zero_eqv init)
  | cons a tl ih =>
    simp only [List.foldl]
    have h1 := ih (init + f a)
    have h2 := ih (QRat.zero + f a)
    have h4 := add_assoc_eqv init (f a) (tl.foldl (fun acc x => acc + f x) QRat.zero)
    have h5 := eqv_add_congr (zero_add_eqv (f a)) (eqv_refl (tl.foldl (fun acc x => acc + f x) QRat.zero))
    exact eqv_trans h1 (eqv_trans h4 (eqv_add_congr (eqv_refl init) (eqv_trans (eqv_symm h5) (eqv_symm h2))))

theorem sumList_nil {α : Type} (f : α → QRat) : sumList ([] : List α) f = QRat.zero := rfl

theorem sumList_cons {α : Type} (a : α) (tl : List α) (f : α → QRat) :
    sumList (a :: tl) f ≈q f a + sumList tl f := by
  unfold sumList; simp only [List.foldl]
  exact eqv_trans (foldl_add_shift tl f (QRat.zero + f a))
    (eqv_add_congr (zero_add_eqv (f a)) (eqv_refl _))

theorem sumList_congr {α : Type} (l : List α) {f g : α → QRat}
    (h : ∀ x ∈ l, f x ≈q g x) : sumList l f ≈q sumList l g := by
  induction l with
  | nil => exact eqv_refl _
  | cons a tl ih =>
    exact eqv_trans (sumList_cons a tl f)
      (eqv_trans (eqv_add_congr (h a (List.Mem.head tl)) (ih (fun x hx => h x (List.Mem.tail a hx))))
        (eqv_symm (sumList_cons a tl g)))

theorem sumList_le_sumList {α : Type} (l : List α) {f g : α → QRat}
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact QRat.le_refl _
  | cons a tl ih =>
    exact le_of_eqv_left (sumList_cons a tl f)
      (le_of_eqv_right (add_le_add (h a (List.Mem.head tl)) (ih (fun x hx => h x (List.Mem.tail a hx))))
        (eqv_symm (sumList_cons a tl g)))

theorem sumList_add {α : Type} (l : List α) (f g : α → QRat) :
    sumList l (fun x => f x + g x) ≈q sumList l f + sumList l g := by
  induction l with
  | nil => exact eqv_symm (add_zero_eqv QRat.zero)
  | cons a tl ih =>
    have step : (f a + g a) + (sumList tl f + sumList tl g) ≈q
        (f a + sumList tl f) + (g a + sumList tl g) := by
      unfold QRat.eqv
      change (((f a).num * ↑(g a).den + (g a).num * ↑(f a).den) * ↑((sumList tl f).den * (sumList tl g).den) +
              ((sumList tl f).num * ↑(sumList tl g).den + (sumList tl g).num * ↑(sumList tl f).den) * ↑((f a).den * (g a).den)) *
              ↑((f a).den * (sumList tl f).den * ((g a).den * (sumList tl g).den)) =
             (((f a).num * ↑(sumList tl f).den + (sumList tl f).num * ↑(f a).den) * ↑((g a).den * (sumList tl g).den) +
              ((g a).num * ↑(sumList tl g).den + (sumList tl g).num * ↑(g a).den) * ↑((f a).den * (sumList tl f).den)) *
              ↑((f a).den * (g a).den * ((sumList tl f).den * (sumList tl g).den))
      simp only [Int.natCast_mul]; grind
    exact eqv_trans (sumList_cons a tl _) (eqv_trans (eqv_add_congr (eqv_refl _) ih)
      (eqv_trans step (eqv_add_congr (eqv_symm (sumList_cons a tl f)) (eqv_symm (sumList_cons a tl g)))))

theorem sumList_sub {α : Type} (l : List α) (f g : α → QRat) :
    sumList l (fun x => f x - g x) ≈q sumList l f - sumList l g := by
  induction l with
  | nil => exact eqv_symm (sub_zero_eqv QRat.zero)
  | cons a tl ih =>
    have step : (f a - g a) + (sumList tl f - sumList tl g) ≈q
        (f a + sumList tl f) - (g a + sumList tl g) := by
      unfold QRat.eqv
      change (((f a).num * ↑(g a).den - (g a).num * ↑(f a).den) * ↑((sumList tl f).den * (sumList tl g).den) +
              ((sumList tl f).num * ↑(sumList tl g).den - (sumList tl g).num * ↑(sumList tl f).den) * ↑((f a).den * (g a).den)) *
              ↑((f a).den * (sumList tl f).den * ((g a).den * (sumList tl g).den)) =
             (((f a).num * ↑(sumList tl f).den + (sumList tl f).num * ↑(f a).den) * ↑((g a).den * (sumList tl g).den) -
              ((g a).num * ↑(sumList tl g).den + (sumList tl g).num * ↑(g a).den) * ↑((f a).den * (sumList tl f).den)) *
              ↑((f a).den * (g a).den * ((sumList tl f).den * (sumList tl g).den))
      simp only [Int.natCast_mul]; grind
    exact eqv_trans (sumList_cons a tl _) (eqv_trans (eqv_add_congr (eqv_refl _) ih)
      (eqv_trans step (eqv_sub_congr (eqv_symm (sumList_cons a tl f)) (eqv_symm (sumList_cons a tl g)))))

theorem sumList_const {α : Type} (l : List α) (c : QRat) :
    sumList l (fun _ => c) ≈q QRat.ofNat l.length * c := by
  induction l with
  | nil =>
    unfold QRat.eqv; change 0 * ((1 * c.den : Nat) : Int) = (0 * c.num) * 1; grind
  | cons a tl ih =>
    have h2 : c + QRat.ofNat tl.length * c ≈q QRat.ofNat (tl.length + 1) * c := by
      unfold QRat.eqv
      change (c.num * ((1 * c.den : Nat) : Int) + ((tl.length : Int) * c.num) * (c.den : Int)) *
             ((1 * c.den : Nat) : Int) =
             (((tl.length + 1 : Nat) : Int) * c.num) * ((c.den * (1 * c.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add]; grind
    exact eqv_trans (sumList_cons a tl _) (eqv_trans (eqv_add_congr (eqv_refl c) ih) h2)

theorem sumList_mul_left {α : Type} (l : List α) (c : QRat) (f : α → QRat) :
    sumList l (fun x => c * f x) ≈q c * sumList l f := by
  induction l with
  | nil =>
    unfold QRat.eqv; change 0 * ((c.den * 1 : Nat) : Int) = (c.num * 0) * 1; grind
  | cons a tl ih =>
    exact eqv_trans (sumList_cons a tl _)
      (eqv_trans (eqv_add_congr (eqv_refl _) ih)
        (eqv_trans (eqv_symm (mul_add_eqv c (f a) (sumList tl f)))
          (eqv_mul_congr (eqv_refl c) (eqv_symm (sumList_cons a tl f)))))

theorem sumList_nonneg {α : Type} (l : List α) {f : α → QRat}
    (h : ∀ x ∈ l, QRat.zero ≤ f x) : QRat.zero ≤ sumList l f := by
  have h0 : sumList l (fun _ => QRat.zero) ≈q QRat.zero := by
    have c := sumList_const l QRat.zero
    have z : QRat.ofNat l.length * QRat.zero ≈q QRat.zero := by
      unfold QRat.eqv; change ((l.length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
    exact eqv_trans c z
  exact le_of_eqv_left (eqv_symm h0) (sumList_le_sumList l h)

/-- Cauchy-Schwarz inequality over any finite list in exact `QRat`:
    `(sumList l f)^2 ≤ l.length * sumList l (fun x => f x * f x)`. -/
theorem cauchy_schwarz_list {α : Type} (l : List α) (f : α → QRat) :
    sumList l f * sumList l f ≤ QRat.ofNat l.length * sumList l (fun x => f x * f x) := by
  have hdouble : QRat.zero ≤
      sumList l (fun x => sumList l (fun y => (f x - f y) * (f x - f y))) :=
    sumList_nonneg l (fun x _ => sumList_nonneg l (fun y _ => QRat.sq_nonneg (f x - f y)))
  have hexp : ∀ a b : QRat, (a - b) * (a - b) ≈q (a * a + b * b) - (a * b + b * a) := by
    intro a b; unfold QRat.eqv
    change ((a.num * ↑b.den - b.num * ↑a.den) * (a.num * ↑b.den - b.num * ↑a.den)) *
           ↑(a.den * a.den * (b.den * b.den) * (a.den * b.den * (b.den * a.den))) =
           ((a.num * a.num * ↑(b.den * b.den) + b.num * b.num * ↑(a.den * a.den)) *
              ↑(a.den * b.den * (b.den * a.den)) -
            (a.num * b.num * ↑(b.den * a.den) + b.num * a.num * ↑(a.den * b.den)) *
              ↑(a.den * a.den * (b.den * b.den))) *
           ↑(a.den * b.den * (a.den * b.den))
    simp only [Int.natCast_mul]; grind
  have hsum : sumList l (fun x => sumList l (fun y => (f x - f y) * (f x - f y))) ≈q
      (QRat.ofNat l.length * sumList l (fun x => f x * f x) +
       QRat.ofNat l.length * sumList l (fun x => f x * f x)) -
      (sumList l f * sumList l f + sumList l f * sumList l f) := by
    have step1 := sumList_congr l (fun x _ => sumList_congr l (fun y _ => hexp (f x) (f y)))
    have step2 := sumList_congr l (fun x _ => sumList_sub l
      (fun y => f x * f x + f y * f y) (fun y => f x * f y + f y * f x))
    have step3 := sumList_sub l
      (fun x => sumList l (fun y => f x * f x + f y * f y))
      (fun x => sumList l (fun y => f x * f y + f y * f x))
    have hL : sumList l (fun x => sumList l (fun y => f x * f x + f y * f y)) ≈q
        QRat.ofNat l.length * sumList l (fun x => f x * f x) +
        QRat.ofNat l.length * sumList l (fun x => f x * f x) := by
      have e1 := sumList_congr l (fun x _ => sumList_add l (fun _ => f x * f x) (fun y => f y * f y))
      have e2 := sumList_add l (fun x => sumList l (fun _ => f x * f x))
                               (fun _ => sumList l (fun y => f y * f y))
      have e3 := eqv_trans (sumList_congr l (fun x _ => sumList_const l (f x * f x)))
          (sumList_mul_left l (QRat.ofNat l.length) (fun x => f x * f x))
      exact eqv_trans e1 (eqv_trans e2 (eqv_add_congr e3 (sumList_const l _)))
    have hR : sumList l (fun x => sumList l (fun y => f x * f y + f y * f x)) ≈q
        sumList l f * sumList l f + sumList l f * sumList l f := by
      have e1 := sumList_congr l (fun x _ => sumList_add l (fun y => f x * f y) (fun y => f y * f x))
      have e2 := sumList_add l (fun x => sumList l (fun y => f x * f y))
                               (fun x => sumList l (fun y => f y * f x))
      have e3 : sumList l (fun x => sumList l (fun y => f x * f y)) ≈q sumList l f * sumList l f :=
        eqv_trans (sumList_congr l (fun x _ => sumList_mul_left l (f x) f))
          (eqv_trans (sumList_congr l (fun x _ => mul_comm_eqv (f x) (sumList l f)))
            (sumList_mul_left l (sumList l f) f))
      have e4 : sumList l (fun x => sumList l (fun y => f y * f x)) ≈q sumList l f * sumList l f :=
        eqv_trans (sumList_congr l (fun x _ => sumList_congr l (fun y _ => mul_comm_eqv (f y) (f x)))) e3
      exact eqv_trans e1 (eqv_trans e2 (eqv_add_congr e3 e4))
    exact eqv_trans step1 (eqv_trans step2 (eqv_trans step3 (eqv_sub_congr hL hR)))
  have hge := le_of_eqv_right hdouble hsum
  have hcancel : ∀ A B : QRat, QRat.zero ≤ (B + B) - (A + A) → A ≤ B := by
    intro A B h
    change (0 : Int) * _ ≤
      ((B.num * ↑B.den + B.num * ↑B.den) * ↑(A.den * A.den) -
       (A.num * ↑A.den + A.num * ↑A.den) * ↑(B.den * B.den)) * 1 at h
    change A.num * (B.den : Int) ≤ B.num * (A.den : Int)
    have hda := den_int_pos A; have hdb := den_int_pos B
    have hpos : (0 : Int) < 2 * (A.den : Int) * (B.den : Int) := Int.mul_pos (by omega) hdb
    simp only [Int.natCast_mul] at h
    have hmul : (A.num * (B.den : Int)) * (2 * (A.den : Int) * (B.den : Int)) ≤
                (B.num * (A.den : Int)) * (2 * (A.den : Int) * (B.den : Int)) := by grind
    exact Int.le_of_mul_le_mul_right hmul hpos
  exact hcancel _ _ hge

/-! ## Section 2: Abstract 2-(N, k, λ) Hypergraph Design & Three-Level Hierarchy -/

/-- A `k`-uniform `2-(N, k, λ)` hypergraph design on `Fin N` (`N > k ≥ 3`). -/
structure Design2 (N k : Nat) where
  hk : 3 ≤ k
  hNk : k < N
  edges : List (List (Fin N))
  m_edges : Nat
  r_deg : Nat
  lam_pair : Nat
  hm_pos : 0 < m_edges
  hr_pos : 0 < r_deg
  hlam_pos : 0 < lam_pair
  card_edges : edges.length = m_edges
  edge_len : ∀ e ∈ edges, e.length = k
  edge_nodup : ∀ e ∈ edges, e.Nodup
  sum_over_edges_v : ∀ f : Fin N → QRat,
    sumList edges (fun e => sumList e f) ≈q QRat.ofNat r_deg * sumFin f
  sum_over_edges_pair : ∀ g : Fin N → Fin N → QRat,
    sumList edges (fun e => sumList e (fun u => sumList (e.filter (fun v => v != u)) (fun v => g u v))) ≈q
    QRat.ofNat lam_pair * sumFin (fun u => sumFin (fun v => if u = v then QRat.zero else g u v))
  sum_over_noninc_pair : ∀ g : Fin N → Fin N → QRat,
    sumList edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u))
      (fun u => sumList e (fun v => g u v))) ≈q
    QRat.ofNat (r_deg - lam_pair) * sumFin (fun u => sumFin (fun v => if u = v then QRat.zero else g u v))
  sum_over_noninc_u : ∀ f : Fin N → QRat,
    sumList edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) f) ≈q
    QRat.ofNat (m_edges - r_deg) * sumFin f
  noninc_count : ∀ e ∈ edges, ((List.finRange N).filter (fun u => !e.contains u)).length = N - k
  id_mk_Nr : m_edges * k = N * r_deg
  id_r_lam : r_deg * (k - 1) = (N - 1) * lam_pair
  hlam_le_r : lam_pair ≤ r_deg
  hr_le_m : r_deg ≤ m_edges

structure SA1Feasible {N k : Nat} (H : Design2 N k) (x : Fin N → QRat) : Prop where
  nonneg : ∀ u, QRat.zero ≤ x u
  le_one : ∀ u, x u ≤ QRat.one
  edge_bound : ∀ e ∈ H.edges, sumList e x ≤ QRat.ofNat (k - 1)

structure SA2Feasible {N k : Nat} (H : Design2 N k) (x : Fin N → QRat)
    (y : Fin N → Fin N → QRat) : Prop where
  sa1 : SA1Feasible H x
  symm : ∀ u v, y u v ≈q y v u
  diag : ∀ u, y u u ≈q x u
  pair_nonneg : ∀ u v, QRat.zero ≤ y u v
  pair_le_x : ∀ u v, y u v ≤ x u
  pair_union : ∀ u v, x u + x v - y u v ≤ QRat.one
  lift_in_pos : ∀ e ∈ H.edges, ∀ u ∈ e,
    sumList (e.filter (fun v => v != u)) (fun v => y u v) ≤ QRat.ofNat (k - 2) * x u
  lift_in_neg : ∀ e ∈ H.edges, ∀ u ∈ e,
    sumList (e.filter (fun v => v != u)) (fun v => x v - y u v) ≤ QRat.ofNat (k - 1) * (QRat.one - x u)
  lift_out_pos : ∀ e ∈ H.edges, ∀ u, !e.contains u →
    sumList e (fun v => y u v) ≤ QRat.ofNat (k - 1) * x u
  lift_out_neg : ∀ e ∈ H.edges, ∀ u, !e.contains u →
    sumList e (fun v => x v - y u v) ≤ QRat.ofNat (k - 1) * (QRat.one - x u)

structure Lasserre1Feasible {N k : Nat} (H : Design2 N k) (x : Fin N → QRat)
    (y : Fin N → Fin N → QRat) : Prop where
  sa1 : SA1Feasible H x
  symm : ∀ u v, y u v ≈q y v u
  diag : ∀ u, y u u ≈q x u
  lift_in_pos : ∀ e ∈ H.edges, ∀ u ∈ e,
    sumList (e.filter (fun v => v != u)) (fun v => y u v) ≤ QRat.ofNat (k - 2) * x u
  psd : ∀ (c0 : QRat) (c : Fin N → QRat),
    QRat.zero ≤ c0 * c0 + (QRat.ofNat 2 * c0) * sumFin (fun u => c u * x u) +
      sumFin (fun u => sumFin (fun v => c u * c v * y u v))

def valSA1 (N k : Nat) (_hk : 3 ≤ k) : QRat :=
  QRat.mkPos (((k - 1) * N : Nat) : Int) k (by omega)

def valSA2 (N k : Nat) (_hk : 3 ≤ k) : QRat :=
  QRat.mkPos (((k - 1) * (k - 1) * N : Nat) : Int) (k * k - k + 1) (by
    have : k ≤ k * k := Nat.le_mul_self k; omega)

def valLasserre1 (N k : Nat) (_hk : 3 ≤ k) : QRat :=
  QRat.mkPos (((k - 2) * N + 1 : Nat) : Int) (k - 1) (by omega)

private theorem filter_bne_length {N : Nat} (l : List (Fin N)) (u : Fin N)
    (hnd : l.Nodup) (hu : u ∈ l) : (l.filter (fun v => v != u)).length + 1 = l.length := by
  induction l with
  | nil => cases hu
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    cases hu with
    | head =>
      simp only [List.filter, bne_self_eq_false, List.length_cons]
      have hnot : tl.filter (fun v => v != u) = tl :=
        List.filter_eq_self.mpr (fun v hv => by
          simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hnd.1 hv)
      rw [hnot]
    | tail _ hmem =>
      have hne : (a != u) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hnd.1 hmem
      simp only [List.filter, hne, List.length_cons]
      have := ih hnd.2 hmem; omega

private theorem sumFin_delta {N : Nat} (u : Fin N) (val : QRat) :
    sumFin (fun v => if u = v then val else QRat.zero) ≈q val := by
  have hgen : ∀ (l : List (Fin N)), l.Nodup →
      sumList l (fun v => if u = v then val else QRat.zero) ≈q
      if u ∈ l then val else QRat.zero := by
    intro l hnd
    induction l with
    | nil => simp [sumList_nil]; exact eqv_refl _
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      have hs := sumList_cons a tl (fun v => if u = v then val else QRat.zero)
      by_cases hua : u = a
      · subst hua
        have htl := ih hnd.2
        simp only [List.mem_cons, true_or, ite_true, ite_eq_right_iff.mpr (fun hm => False.elim (hnd.1 hm))] at htl ⊢
        exact eqv_trans hs (eqv_trans (eqv_add_congr (by simp [eqv_refl]) htl) (add_zero_eqv val))
      · have htl := ih hnd.2
        simp only [List.mem_cons, hua, false_or] at htl ⊢
        have hif : (if u = a then val else QRat.zero) = QRat.zero := ite_eq_right_iff.mpr (fun h => False.elim (hua h))
        exact eqv_trans hs (eqv_trans (eqv_add_congr (by rw [hif]; exact eqv_refl _) (eqv_refl _))
          (eqv_trans (zero_add_eqv _) htl))
  have res := hgen (List.finRange N) (List.nodup_finRange N)
  simp only [List.mem_finRange, ite_true] at res
  exact res

/-! ### Theorem 1: Exact Basic LP (`SA_1`) Value `((k-1)/k) * N` -/

theorem sa1_exact_upper {N k : Nat} (H : Design2 N k) {x : Fin N → QRat}
    (hx : SA1Feasible H x) : sumFin x ≤ valSA1 N k H.hk := by
  have hsum := sumList_le_sumList H.edges (fun e he => hx.edge_bound e he)
  have hR : sumList H.edges (fun _ => QRat.ofNat (k - 1)) ≈q
      QRat.ofNat H.m_edges * QRat.ofNat (k - 1) := by
    have c := sumList_const H.edges (QRat.ofNat (k - 1)); rw [H.card_edges] at c; exact c
  have h1 : QRat.ofNat H.r_deg * sumFin x ≤ QRat.ofNat H.m_edges * QRat.ofNat (k - 1) :=
    le_of_eqv_left (eqv_symm (H.sum_over_edges_v x)) (le_of_eqv_right hsum hR)
  change (H.r_deg : Int) * (sumFin x).num * ((1 * 1 : Nat) : Int) ≤
         ((H.m_edges : Int) * ((k - 1 : Nat) : Int)) * ((1 * (sumFin x).den : Nat) : Int) at h1
  change (sumFin x).num * (k : Int) ≤ (((k - 1) * N : Nat) : Int) * ((sumFin x).den : Int)
  have hmkI : (H.m_edges : Int) * (k : Int) = (N : Int) * (H.r_deg : Int) := by exact_mod_cast H.id_mk_Nr
  have hkI : (0 : Int) < (k : Int) := by have := H.hk; omega
  have hrI : (0 : Int) < (H.r_deg : Int) := by have := H.hr_pos; omega
  have hstep := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hkI)
  simp only [Nat.one_mul, Int.natCast_one, Int.mul_one] at hstep
  rw [Int.natCast_mul]
  have eL : (H.r_deg : Int) * (sumFin x).num * (k : Int) = ((sumFin x).num * (k : Int)) * (H.r_deg : Int) := by grind
  have eR : (H.m_edges : Int) * ((k - 1 : Nat) : Int) * ((sumFin x).den : Int) * (k : Int) =
      ((((k - 1 : Nat) : Int) * (N : Int)) * ((sumFin x).den : Int)) * (H.r_deg : Int) := by grind
  rw [eL, eR] at hstep
  exact Int.le_of_mul_le_mul_right hstep hrI

theorem sa1_primal_exact {N k : Nat} (H : Design2 N k) :
    let x : Fin N → QRat := fun _ => QRat.mkPos ((k - 1 : Nat) : Int) k (by have := H.hk; omega)
    SA1Feasible H x ∧ sumFin x ≈q valSA1 N k H.hk := by
  have hk := H.hk
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro _; change (0 : Int) * (k : Int) ≤ ((k - 1 : Nat) : Int) * 1; omega
  · intro _; change ((k - 1 : Nat) : Int) * 1 ≤ 1 * (k : Int); omega
  · intro e he
    have hc := sumList_const e (QRat.mkPos ((k - 1 : Nat) : Int) k (by omega))
    rw [H.edge_len e he] at hc
    refine le_of_eqv_left hc ?_
    change ((k : Int) * ((k - 1 : Nat) : Int)) * 1 ≤ ((k - 1 : Nat) : Int) * ((1 * k : Nat) : Int)
    simp only [Nat.one_mul]; grind
  · unfold sumFin
    have hc := sumList_const (List.finRange N) (QRat.mkPos ((k - 1 : Nat) : Int) k (by omega))
    rw [List.length_finRange] at hc
    refine eqv_trans hc ?_
    unfold QRat.eqv valSA1
    change ((N : Int) * ((k - 1 : Nat) : Int)) * (k : Int) =
           (((k - 1) * N : Nat) : Int) * ((1 * k : Nat) : Int)
    simp only [Nat.one_mul, Int.natCast_mul]; grind

/-! ### Key Pair-Sum Bound Shared by Both `SA_2` and `Lasserre_1` -/

theorem pair_sum_upper_of_lift_in {N k : Nat} (H : Design2 N k)
    {x : Fin N → QRat} {y : Fin N → Fin N → QRat}
    (hlift : ∀ e ∈ H.edges, ∀ u ∈ e,
      sumList (e.filter (fun v => v != u)) (fun v => y u v) ≤ QRat.ofNat (k - 2) * x u) :
    QRat.ofNat (k - 1) * sumFin (fun u => sumFin (fun v => if u = v then QRat.zero else y u v)) ≤
    QRat.ofNat ((k - 2) * (N - 1)) * sumFin x := by
  let S1 := sumFin x
  let S2 := sumFin (fun u => sumFin (fun v => if u = v then QRat.zero else y u v))
  have h1 := sumList_le_sumList H.edges (fun e he => sumList_le_sumList e (fun u hu => hlift e he u hu))
  have hR : sumList H.edges (fun e => sumList e (fun u => QRat.ofNat (k - 2) * x u)) ≈q
      QRat.ofNat (H.r_deg * (k - 2)) * S1 := by
    have e1 := sumList_congr H.edges (fun e _ => sumList_mul_left e (QRat.ofNat (k - 2)) x)
    have e2 := sumList_mul_left H.edges (QRat.ofNat (k - 2)) (fun e => sumList e x)
    have e4 : QRat.ofNat (k - 2) * (QRat.ofNat H.r_deg * S1) ≈q QRat.ofNat (H.r_deg * (k - 2)) * S1 := by
      unfold QRat.eqv
      change (((k - 2 : Nat) : Int) * ((H.r_deg : Int) * S1.num)) * ((1 * S1.den : Nat) : Int) =
             (((H.r_deg * (k - 2) : Nat) : Int) * S1.num) * ((1 * (1 * S1.den) : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul]; grind
    exact eqv_trans e1 (eqv_trans e2 (eqv_trans (eqv_mul_congr (eqv_refl _) (H.sum_over_edges_v x)) e4))
  have hineq := le_of_eqv_left (eqv_symm (H.sum_over_edges_pair y)) (le_of_eqv_right h1 hR)
  change (H.lam_pair : Int) * S2.num * ((1 * S1.den : Nat) : Int) ≤
         ((H.r_deg * (k - 2) : Nat) : Int) * S1.num * ((1 * S2.den : Nat) : Int) at hineq
  change ((k - 1 : Nat) : Int) * S2.num * ((1 * S1.den : Nat) : Int) ≤
         (((k - 2) * (N - 1) : Nat) : Int) * S1.num * ((1 * S2.den : Nat) : Int)
  have hk1pos : (0 : Int) < ((k - 1 : Nat) : Int) := by have := H.hk; omega
  have hlamI : (0 : Int) < (H.lam_pair : Int) := by have := H.hlam_pos; omega
  have hrlamI : (H.r_deg : Int) * ((k - 1 : Nat) : Int) = ((N - 1 : Nat) : Int) * (H.lam_pair : Int) := by
    exact_mod_cast H.id_r_lam
  have hstep := Int.mul_le_mul_of_nonneg_left hineq (Int.le_of_lt hk1pos)
  simp only [Nat.one_mul, Int.natCast_mul] at hstep ⊢
  have eL : ((k - 1 : Nat) : Int) * ((H.lam_pair : Int) * S2.num * (S1.den : Int)) =
      (((k - 1 : Nat) : Int) * S2.num * (S1.den : Int)) * (H.lam_pair : Int) := by grind
  have eR : ((k - 1 : Nat) : Int) * ((H.r_deg : Int) * ((k - 2 : Nat) : Int) * S1.num * (S2.den : Int)) =
      ((((k - 2 : Nat) : Int) * ((N - 1 : Nat) : Int)) * S1.num * (S2.den : Int)) * (H.lam_pair : Int) := by grind
  rw [eL, eR] at hstep
  exact Int.le_of_mul_le_mul_right hstep hlamI

/-! ### Theorem 2: Exact Level-2 Sherali-Adams (`SA_2`) Value `((k-1)^2 / (k^2 - k + 1)) * N` -/

theorem sa2_exact_upper {N k : Nat} (H : Design2 N k)
    {x : Fin N → QRat} {y : Fin N → Fin N → QRat}
    (hsa : SA2Feasible H x y) : sumFin x ≤ valSA2 N k H.hk := by
  let S1 := sumFin x
  let S2 := sumFin (fun u => sumFin (fun v => if u = v then QRat.zero else y u v))
  have hpair := pair_sum_upper_of_lift_in H hsa.lift_in_pos
  have hout :
      sumList H.edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u))
        (fun u => sumList e (fun v => x v - y u v))) ≤
      sumList H.edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u))
        (fun u => QRat.ofNat (k - 1) * (QRat.one - x u))) :=
    sumList_le_sumList H.edges (fun e he =>
      sumList_le_sumList ((List.finRange N).filter (fun u => !e.contains u))
        (fun u hu => hsa.lift_out_neg e he u (List.mem_filter.mp hu).2))
  have hLHS : sumList H.edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u))
        (fun u => sumList e (fun v => x v - y u v))) ≈q
      QRat.ofNat ((N - k) * H.r_deg) * S1 - QRat.ofNat (H.r_deg - H.lam_pair) * S2 := by
    have e1 := sumList_congr H.edges (fun e _ =>
      sumList_congr ((List.finRange N).filter (fun u => !e.contains u)) (fun u _ => sumList_sub e x (fun v => y u v)))
    have e2 := sumList_congr H.edges (fun e _ =>
      sumList_sub ((List.finRange N).filter (fun u => !e.contains u)) (fun _ => sumList e x) (fun u => sumList e (fun v => y u v)))
    have e3 := sumList_sub H.edges
      (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) (fun _ => sumList e x))
      (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) (fun u => sumList e (fun v => y u v)))
    have hL1 : sumList H.edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) (fun _ => sumList e x)) ≈q
        QRat.ofNat ((N - k) * H.r_deg) * S1 := by
      have p1 := sumList_congr H.edges (fun e he => by
        have c := sumList_const ((List.finRange N).filter (fun u => !e.contains u)) (sumList e x)
        rw [H.noninc_count e he] at c; exact c)
      have p2 := sumList_mul_left H.edges (QRat.ofNat (N - k)) (fun e => sumList e x)
      have p4 : QRat.ofNat (N - k) * (QRat.ofNat H.r_deg * S1) ≈q QRat.ofNat ((N - k) * H.r_deg) * S1 := by
        unfold QRat.eqv
        change (((N - k : Nat) : Int) * ((H.r_deg : Int) * S1.num)) * ((1 * S1.den : Nat) : Int) =
               ((((N - k) * H.r_deg : Nat) : Int) * S1.num) * ((1 * (1 * S1.den) : Nat) : Int)
        simp only [Nat.one_mul, Int.natCast_mul]; grind
      exact eqv_trans p1 (eqv_trans p2 (eqv_trans (eqv_mul_congr (eqv_refl _) (H.sum_over_edges_v x)) p4))
    exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_sub_congr hL1 (H.sum_over_noninc_pair y))))
  have hRHS : sumList H.edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u))
        (fun u => QRat.ofNat (k - 1) * (QRat.one - x u))) ≈q
      QRat.ofNat ((k - 1) * H.m_edges * (N - k)) - QRat.ofNat ((k - 1) * (H.m_edges - H.r_deg)) * S1 := by
    have e1 := sumList_congr H.edges (fun e _ =>
      sumList_mul_left ((List.finRange N).filter (fun u => !e.contains u)) (QRat.ofNat (k - 1)) (fun u => QRat.one - x u))
    have e2 := sumList_mul_left H.edges (QRat.ofNat (k - 1))
      (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) (fun u => QRat.one - x u))
    have e3 : sumList H.edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) (fun u => QRat.one - x u)) ≈q
        QRat.ofNat (H.m_edges * (N - k)) - QRat.ofNat (H.m_edges - H.r_deg) * S1 := by
      have p1 := sumList_congr H.edges (fun e _ =>
        sumList_sub ((List.finRange N).filter (fun u => !e.contains u)) (fun _ => QRat.one) x)
      have p2 := sumList_sub H.edges
        (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) (fun _ => QRat.one))
        (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) x)
      have p3 : sumList H.edges (fun e => sumList ((List.finRange N).filter (fun u => !e.contains u)) (fun _ => QRat.one)) ≈q
          QRat.ofNat (H.m_edges * (N - k)) := by
        have q1 := sumList_congr H.edges (fun e he => by
          have c := sumList_const ((List.finRange N).filter (fun u => !e.contains u)) QRat.one
          rw [H.noninc_count e he] at c; exact eqv_trans c (mul_one_eqv _))
        have q2 := sumList_const H.edges (QRat.ofNat (N - k)); rw [H.card_edges] at q2
        have q3 : QRat.ofNat H.m_edges * QRat.ofNat (N - k) ≈q QRat.ofNat (H.m_edges * (N - k)) := by
          unfold QRat.eqv; change ((H.m_edges : Int) * ((N - k : Nat) : Int)) * 1 =
            (((H.m_edges * (N - k) : Nat) : Int)) * ((1 * 1 : Nat) : Int)
          simp only [Nat.one_mul, Int.natCast_mul]; grind
        exact eqv_trans q1 (eqv_trans q2 q3)
      exact eqv_trans p1 (eqv_trans p2 (eqv_sub_congr p3 (H.sum_over_noninc_u x)))
    have e4 : QRat.ofNat (k - 1) * (QRat.ofNat (H.m_edges * (N - k)) - QRat.ofNat (H.m_edges - H.r_deg) * S1) ≈q
        QRat.ofNat ((k - 1) * H.m_edges * (N - k)) - QRat.ofNat ((k - 1) * (H.m_edges - H.r_deg)) * S1 := by
      unfold QRat.eqv
      change (((k - 1 : Nat) : Int) * ((((H.m_edges * (N - k) : Nat) : Int)) * ((1 * S1.den : Nat) : Int) -
               (((H.m_edges - H.r_deg : Nat) : Int) * S1.num) * 1)) * ((1 * (1 * S1.den) : Nat) : Int) =
             ((((k - 1) * H.m_edges * (N - k) : Nat) : Int) * ((1 * S1.den : Nat) : Int) -
               ((((k - 1) * (H.m_edges - H.r_deg) : Nat) : Int) * S1.num) * 1) * ((1 * (1 * (1 * S1.den)) : Nat) : Int)
      simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul]; grind
    exact eqv_trans e1 (eqv_trans e2 (eqv_trans (eqv_mul_congr (eqv_refl _) e3) e4))
  have hmain := le_of_eqv_left (eqv_symm hLHS) (le_of_eqv_right hout hRHS)
  have hk := H.hk; have hNk := H.hNk
  have hpI : ((k - 1 : Nat) : Int) * S2.num * (S1.den : Int) ≤
      (((k - 2) * (N - 1) : Nat) : Int) * S1.num * (S2.den : Int) := by
    change ((k - 1 : Nat) : Int) * S2.num * ((1 * S1.den : Nat) : Int) ≤
           (((k - 2) * (N - 1) : Nat) : Int) * S1.num * ((1 * S2.den : Nat) : Int) at hpair
    simp only [Nat.one_mul] at hpair; exact hpair
  have hmI : (((N - k) * H.r_deg : Nat) : Int) * S1.num * (S2.den : Int) -
             ((H.r_deg - H.lam_pair : Nat) : Int) * S2.num * (S1.den : Int) ≤
             (((k - 1) * H.m_edges * (N - k) : Nat) : Int) * (S1.den : Int) * (S2.den : Int) -
             (((k - 1) * (H.m_edges - H.r_deg) : Nat) : Int) * S1.num * (S2.den : Int) := by
    change (((((N - k) * H.r_deg : Nat) : Int) * S1.num * ((1 * S2.den : Nat) : Int) -
             ((H.r_deg - H.lam_pair : Nat) : Int) * S2.num * ((1 * S1.den : Nat) : Int)) *
             ((1 * (1 * S1.den) : Nat) : Int)) ≤
           (((((k - 1) * H.m_edges * (N - k) : Nat) : Int) * ((1 * S1.den : Nat) : Int) -
             (((k - 1) * (H.m_edges - H.r_deg) : Nat) : Int) * S1.num * 1) *
             (((1 * S1.den) * (1 * S2.den) : Nat) : Int)) at hmain
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul] at hmain ⊢
    have hmul : ((((N - k : Nat) : Int) * (H.r_deg : Int) * S1.num * (S2.den : Int) -
                 ((H.r_deg - H.lam_pair : Nat) : Int) * S2.num * (S1.den : Int))) * (S1.den : Int) ≤
                ((((k - 1 : Nat) : Int) * (H.m_edges : Int) * ((N - k : Nat) : Int) * (S1.den : Int) * (S2.den : Int) -
                 ((k - 1 : Nat) : Int) * ((H.m_edges - H.r_deg : Nat) : Int) * S1.num * (S2.den : Int))) * (S1.den : Int) := by grind
    exact Int.le_of_mul_le_mul_right hmul (den_int_pos S1)
  have hC1 : (0 : Int) ≤ (k : Int) * ((k - 1 : Nat) : Int) * ((N - 1 : Nat) : Int) := by
    have : 0 ≤ k * (k - 1) * (N - 1) := Nat.zero_le _; exact_mod_cast this
  have hC2 : (0 : Int) ≤ (k : Int) * ((N - 1 : Nat) : Int) * ((H.r_deg - H.lam_pair : Nat) : Int) := by
    have : 0 ≤ k * (N - 1) * (H.r_deg - H.lam_pair) := Nat.zero_le _; exact_mod_cast this
  have hsum_ineq := Int.add_le_add (Int.mul_le_mul_of_nonneg_left hmI hC1) (Int.mul_le_mul_of_nonneg_left hpI hC2)
  have hmkI : (H.m_edges : Int) * (k : Int) = (N : Int) * (H.r_deg : Int) := by exact_mod_cast H.id_mk_Nr
  have hrlamI : (H.r_deg : Int) * ((k - 1 : Nat) : Int) = ((N - 1 : Nat) : Int) * (H.lam_pair : Int) := by
    exact_mod_cast H.id_r_lam
  have hrl_sub : ((H.r_deg - H.lam_pair : Nat) : Int) = (H.r_deg : Int) - (H.lam_pair : Int) := by
    have := H.hlam_le_r; omega
  have hmr_sub : ((H.m_edges - H.r_deg : Nat) : Int) = (H.m_edges : Int) - (H.r_deg : Int) := by
    have := H.hr_le_m; omega
  have hNk_sub : ((N - k : Nat) : Int) = (N : Int) - (k : Int) := by omega
  have hN1_sub : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by omega
  have hk1_sub : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  have hk2_sub : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
  have hD_sub : ((k * k - k + 1 : Nat) : Int) = (k : Int) * (k : Int) - (k : Int) + 1 := by
    have : k ≤ k * k := Nat.le_mul_self k; omega
  have hF_pos : (0 : Int) < (((N - 1) * (N - k) * H.r_deg : Nat) : Int) * (S2.den : Int) := by
    have hf : 0 < (N - 1) * (N - k) * H.r_deg := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) H.hr_pos
    exact Int.mul_pos (by exact_mod_cast hf) (den_int_pos S2)
  have hsum_ineq' :
      ((k : Int) * ((k - 1 : Nat) : Int) * ((N - 1 : Nat) : Int) *
        ((((N - k) * H.r_deg : Nat) : Int) * S1.num * (S2.den : Int) -
         ((H.r_deg - H.lam_pair : Nat) : Int) * S2.num * (S1.den : Int)) +
       (k : Int) * ((N - 1 : Nat) : Int) * ((H.r_deg - H.lam_pair : Nat) : Int) *
        (((k - 1 : Nat) : Int) * S2.num * (S1.den : Int))) ≤
      ((k : Int) * ((k - 1 : Nat) : Int) * ((N - 1 : Nat) : Int) *
        ((((k - 1) * H.m_edges * (N - k) : Nat) : Int) * (S1.den : Int) * (S2.den : Int) -
         (((k - 1) * (H.m_edges - H.r_deg) : Nat) : Int) * S1.num * (S2.den : Int)) +
       (k : Int) * ((N - 1 : Nat) : Int) * ((H.r_deg - H.lam_pair : Nat) : Int) *
        ((((k - 2) * (N - 1) : Nat) : Int) * S1.num * (S2.den : Int))) := hsum_ineq
  change S1.num * ((k * k - k + 1 : Nat) : Int) ≤ (((k - 1) * (k - 1) * N : Nat) : Int) * (S1.den : Int)
  simp only [Int.natCast_mul] at hsum_ineq' hF_pos ⊢
  have hdiff_eq :
      ((((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (N : Int)) * (S1.den : Int)) *
        (((N - 1 : Nat) : Int) * ((N - k : Nat) : Int) * (H.r_deg : Int) * (S2.den : Int)) -
      (S1.num * ((k * k - k + 1 : Nat) : Int)) *
        (((N - 1 : Nat) : Int) * ((N - k : Nat) : Int) * (H.r_deg : Int) * (S2.den : Int)) =
      ((k : Int) * ((k - 1 : Nat) : Int) * ((N - 1 : Nat) : Int) *
        (((k - 1 : Nat) : Int) * (H.m_edges : Int) * ((N - k : Nat) : Int) * (S1.den : Int) * (S2.den : Int) -
         ((k - 1 : Nat) : Int) * ((H.m_edges - H.r_deg : Nat) : Int) * S1.num * (S2.den : Int)) +
       (k : Int) * ((N - 1 : Nat) : Int) * ((H.r_deg - H.lam_pair : Nat) : Int) *
        (((k - 2 : Nat) : Int) * ((N - 1 : Nat) : Int) * S1.num * (S2.den : Int))) -
      ((k : Int) * ((k - 1 : Nat) : Int) * ((N - 1 : Nat) : Int) *
        (((N - k : Nat) : Int) * (H.r_deg : Int) * S1.num * (S2.den : Int) -
         ((H.r_deg - H.lam_pair : Nat) : Int) * S2.num * (S1.den : Int)) +
       (k : Int) * ((N - 1 : Nat) : Int) * ((H.r_deg - H.lam_pair : Nat) : Int) *
        (((k - 1 : Nat) : Int) * S2.num * (S1.den : Int))) := by grind
  have hfinal : (S1.num * ((k * k - k + 1 : Nat) : Int)) *
      (((N - 1 : Nat) : Int) * ((N - k : Nat) : Int) * (H.r_deg : Int) * (S2.den : Int)) ≤
      ((((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (N : Int)) * (S1.den : Int)) *
      (((N - 1 : Nat) : Int) * ((N - k : Nat) : Int) * (H.r_deg : Int) * (S2.den : Int)) := by omega
  exact Int.le_of_mul_le_mul_right hfinal hF_pos

theorem sa2_primal_exact {N k : Nat} (H : Design2 N k) :
    let D := k * k - k + 1
    let hD : 0 < D := by have := H.hk; have : k ≤ k * k := Nat.le_mul_self k; omega
    let x0 := QRat.mkPos (((k - 1) * (k - 1) : Nat) : Int) D hD
    let y0 := QRat.mkPos (((k - 1) * (k - 2) : Nat) : Int) D hD
    let x : Fin N → QRat := fun _ => x0
    let y : Fin N → Fin N → QRat := fun u v => if u = v then x0 else y0
    SA2Feasible H x y ∧ sumFin x ≈q valSA2 N k H.hk := by
  intro D hD x0 y0 x y
  have hk := H.hk
  have hD_int : (D : Int) = ((k : Int) * (k : Int) - (k : Int) + 1) := by
    have : k ≤ k * k := Nat.le_mul_self k; omega
  have hk1_int : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  have hk2_int : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
  have hD_pos : (0 : Int) < (D : Int) := by omega
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _; change (0 : Int) * (D : Int) ≤ (((k - 1) * (k - 1) : Nat) : Int) * 1; omega
  · intro _; change (((k - 1) * (k - 1) : Nat) : Int) * 1 ≤ 1 * (D : Int)
    rw [Int.natCast_mul]
    have : (D : Int) - ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) = (k : Int) := by grind
    omega
  · intro e he
    have hc := sumList_const e x0; rw [H.edge_len e he] at hc
    refine le_of_eqv_left hc ?_
    change ((k : Int) * (((k - 1) * (k - 1) : Nat) : Int)) * 1 ≤ ((k - 1 : Nat) : Int) * ((1 * D : Nat) : Int)
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul]
    have hdiff : ((k - 1 : Nat) : Int) * (D : Int) - (k : Int) * (((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int)) =
        ((k - 1 : Nat) : Int) := by grind
    omega
  · intro u v; dsimp only [y]; split <;> split <;> first | exact eqv_refl _ | omega
  · intro u; dsimp only [y, x]; simp only [ite_true]; exact eqv_refl _
  · intro u v; dsimp only [y]; split
    · change (0 : Int) * (D : Int) ≤ (((k - 1) * (k - 1) : Nat) : Int) * 1; omega
    · change (0 : Int) * (D : Int) ≤ (((k - 1) * (k - 2) : Nat) : Int) * 1; omega
  · intro u v; dsimp only [y, x]; split
    · exact QRat.le_refl x0
    · change (((k - 1) * (k - 2) : Nat) : Int) * (D : Int) ≤ (((k - 1) * (k - 1) : Nat) : Int) * (D : Int)
      rw [Int.natCast_mul, Int.natCast_mul]
      have hdiff : ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (D : Int) -
          ((k - 1 : Nat) : Int) * ((k - 2 : Nat) : Int) * (D : Int) = ((k - 1 : Nat) : Int) * (D : Int) := by grind
      have hnn : (0 : Int) ≤ ((k - 1 : Nat) : Int) * (D : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
  · intro u v; dsimp only [y, x]; split
    · change (((((k - 1) * (k - 1) : Nat) : Int) * (D : Int) + (((k - 1) * (k - 1) : Nat) : Int) * (D : Int)) * (D : Int) -
              (((k - 1) * (k - 1) : Nat) : Int) * ((D * D : Nat) : Int)) * 1 ≤ 1 * (((D * D) * D : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
      have hdiff : (D : Int) * (D : Int) * (D : Int) -
          ((((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (D : Int) +
            ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (D : Int)) * (D : Int) -
           ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * ((D : Int) * (D : Int))) =
          (k : Int) * ((D : Int) * (D : Int)) := by grind
      have hnn : (0 : Int) ≤ (k : Int) * ((D : Int) * (D : Int)) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      omega
    · change (((((k - 1) * (k - 1) : Nat) : Int) * (D : Int) + (((k - 1) * (k - 1) : Nat) : Int) * (D : Int)) * (D : Int) -
              (((k - 1) * (k - 2) : Nat) : Int) * ((D * D : Nat) : Int)) * 1 ≤ 1 * (((D * D) * D : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
      have hdiff : (D : Int) * (D : Int) * (D : Int) -
          ((((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (D : Int) +
            ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (D : Int)) * (D : Int) -
           ((k - 1 : Nat) : Int) * ((k - 2 : Nat) : Int) * ((D : Int) * (D : Int))) =
          (D : Int) * (D : Int) := by grind
      have hnn : (0 : Int) ≤ (D : Int) * (D : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
  · intro e he u hu
    have hcongr := sumList_congr (e.filter (fun v => v != u)) (fun v hv => by
      have hne : v ≠ u := by simpa [bne_iff_ne] using (List.mem_filter.mp hv).2
      change (if u = v then x0 else y0) ≈q y0
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h.symm))]; exact eqv_refl _)
    have hc := sumList_const (e.filter (fun v => v != u)) y0
    have hflen : (e.filter (fun v => v != u)).length = k - 1 := by
      have := filter_bne_length e u (H.edge_nodup e he) hu; have := H.edge_len e he; omega
    rw [hflen] at hc
    refine le_of_eqv_left (eqv_trans hcongr hc) ?_
    change ((k - 1 : Nat) : Int) * (((k - 1) * (k - 2) : Nat) : Int) * ((1 * D : Nat) : Int) ≤
           ((k - 2 : Nat) : Int) * (((k - 1) * (k - 1) : Nat) : Int) * ((1 * D : Nat) : Int)
    simp only [Nat.one_mul, Int.natCast_mul]; grind
  · intro e he u hu
    have hcongr := sumList_congr (e.filter (fun v => v != u)) (fun v hv => by
      have hne : v ≠ u := by simpa [bne_iff_ne] using (List.mem_filter.mp hv).2
      change x0 - (if u = v then x0 else y0) ≈q x0 - y0
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h.symm))]; exact eqv_refl _)
    have hc := sumList_const (e.filter (fun v => v != u)) (x0 - y0)
    have hflen : (e.filter (fun v => v != u)).length = k - 1 := by
      have := filter_bne_length e u (H.edge_nodup e he) hu; have := H.edge_len e he; omega
    rw [hflen] at hc
    refine le_of_eqv_left (eqv_trans hcongr hc) ?_
    refine mul_le_mul_of_nonneg_left (by change (0 : Int) * 1 ≤ ((k - 1 : Nat) : Int) * 1; omega) ?_
    change ((((k - 1) * (k - 1) : Nat) : Int) * (D : Int) - (((k - 1) * (k - 2) : Nat) : Int) * (D : Int)) * ((1 * D : Nat) : Int) ≤
           (1 * (D : Int) - (((k - 1) * (k - 1) : Nat) : Int) * 1) * ((D * D : Nat) : Int)
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]
    have hdiff : ((D : Int) - ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int)) * ((D : Int) * (D : Int)) -
        (((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (D : Int) - ((k - 1 : Nat) : Int) * ((k - 2 : Nat) : Int) * (D : Int)) * (D : Int) =
        (D : Int) * (D : Int) := by grind
    have hnn : (0 : Int) ≤ (D : Int) * (D : Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  · intro e he u hu
    have hcongr := sumList_congr e (fun v hv => by
      have hne : u ≠ v := by intro heq; subst heq; have hmem := List.contains_iff_mem.mpr hv; rw [hmem] at hu; simp at hu
      change (if u = v then x0 else y0) ≈q y0
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]; exact eqv_refl _)
    have hc := sumList_const e y0; rw [H.edge_len e he] at hc
    refine le_of_eqv_left (eqv_trans hcongr hc) ?_
    change ((k : Int) * (((k - 1) * (k - 2) : Nat) : Int)) * ((1 * D : Nat) : Int) ≤
           (((k - 1 : Nat) : Int) * (((k - 1) * (k - 1) : Nat) : Int)) * ((1 * D : Nat) : Int)
    simp only [Nat.one_mul, Int.natCast_mul]
    have hdiff : ((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int)) * (D : Int) -
        (k : Int) * (((k - 1 : Nat) : Int) * ((k - 2 : Nat) : Int)) * (D : Int) =
        ((k - 1 : Nat) : Int) * (D : Int) := by grind
    have hnn : (0 : Int) ≤ ((k - 1 : Nat) : Int) * (D : Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  · intro e he u hu
    have hcongr := sumList_congr e (fun v hv => by
      have hne : u ≠ v := by intro heq; subst heq; have hmem := List.contains_iff_mem.mpr hv; rw [hmem] at hu; simp at hu
      change x0 - (if u = v then x0 else y0) ≈q x0 - y0
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]; exact eqv_refl _)
    have hc := sumList_const e (x0 - y0); rw [H.edge_len e he] at hc
    refine le_of_eqv_left (eqv_trans hcongr hc) ?_
    change ((k : Int) * ((((k - 1) * (k - 1) : Nat) : Int) * (D : Int) - (((k - 1) * (k - 2) : Nat) : Int) * (D : Int))) *
             ((1 * (1 * D) : Nat) : Int) ≤
           (((k - 1 : Nat) : Int) * (1 * (D : Int) - (((k - 1) * (k - 1) : Nat) : Int) * 1)) *
             ((1 * (D * D) : Nat) : Int)
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]
    exact Int.le_of_eq (by grind)
  · unfold sumFin
    have hc := sumList_const (List.finRange N) x0; rw [List.length_finRange] at hc
    refine eqv_trans hc ?_
    unfold QRat.eqv valSA2
    change ((N : Int) * (((k - 1) * (k - 1) : Nat) : Int)) * (D : Int) =
           (((k - 1) * (k - 1) * N : Nat) : Int) * ((1 * D : Nat) : Int)
    simp only [Nat.one_mul, Int.natCast_mul]; grind

/-! ### Theorem 3: Exact Degree-2 Lasserre / SOS (`Lasserre_1`) Value `((k-2)/(k-1)) * N + 1/(k-1)` -/

theorem lasserre1_exact_upper {N k : Nat} (H : Design2 N k)
    {x : Fin N → QRat} {y : Fin N → Fin N → QRat}
    (hlas : Lasserre1Feasible H x y) : sumFin x ≤ valLasserre1 N k H.hk := by
  let S1 := sumFin x
  let S2 := sumFin (fun u => sumFin (fun v => if u = v then QRat.zero else y u v))
  have hpair := pair_sum_upper_of_lift_in H hlas.lift_in_pos
  have hpsd := hlas.psd (-S1) (fun _ => QRat.one)
  have hS1_eq : sumFin (fun u => QRat.one * x u) ≈q S1 :=
    sumList_congr (List.finRange N) (fun u _ => one_mul_eqv (x u))
  have hY_eq : sumFin (fun u => sumFin (fun v => QRat.one * QRat.one * y u v)) ≈q S1 + S2 := by
    have hsplit : ∀ u : Fin N, sumFin (fun v => QRat.one * QRat.one * y u v) ≈q
        x u + sumFin (fun v => if u = v then QRat.zero else y u v) := by
      intro u
      have e1 : sumFin (fun v => QRat.one * QRat.one * y u v) ≈q sumFin (fun v => y u v) :=
        sumList_congr (List.finRange N) (fun v _ => eqv_trans (eqv_mul_congr (one_mul_eqv QRat.one) (eqv_refl _)) (one_mul_eqv _))
      have e2 : sumFin (fun v => y u v) ≈q
          sumFin (fun v => (if u = v then x u else QRat.zero) + (if u = v then QRat.zero else y u v)) :=
        sumList_congr (List.finRange N) (fun v _ => by
          by_cases h : u = v
          · subst h; simp only [ite_true]; exact eqv_trans (hlas.diag u) (eqv_symm (add_zero_eqv (x u)))
          · simp only [ite_eq_right_iff.mpr (fun heq => False.elim (h heq))]; exact eqv_symm (zero_add_eqv (y u v)))
      exact eqv_trans e1 (eqv_trans e2 (eqv_trans (sumList_add (List.finRange N) _ _)
        (eqv_add_congr (sumFin_delta u (x u)) (eqv_refl _))))
    exact eqv_trans (sumList_congr (List.finRange N) (fun u _ => hsplit u)) (sumList_add (List.finRange N) x _)
  have hschur : S1 * S1 ≤ S1 + S2 := by
    have p2 : (-S1) * (-S1) + (QRat.ofNat 2 * (-S1)) * S1 ≈q -(S1 * S1) := by
      unfold QRat.eqv
      change (((-S1.num) * (-S1.num)) * ((1 * S1.den * S1.den : Nat) : Int) +
              ((2 * (-S1.num)) * S1.num) * ((S1.den * S1.den : Nat) : Int)) * ((S1.den * S1.den : Nat) : Int) =
             (-(S1.num * S1.num)) * (((S1.den * S1.den) * (1 * S1.den * S1.den) : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul]; grind
    have p3 : -(S1 * S1) + (S1 + S2) ≈q (S1 + S2) - S1 * S1 := by
      unfold QRat.eqv
      change ((-(S1 * S1).num) * ↑(S1 + S2).den + (S1 + S2).num * ↑(S1 * S1).den) * ↑((S1 + S2).den * (S1 * S1).den) =
             ((S1 + S2).num * ↑(S1 * S1).den - (S1 * S1).num * ↑(S1 + S2).den) * ↑((S1 * S1).den * (S1 + S2).den)
      simp only [Int.natCast_mul]; grind
    have hrew := eqv_trans
      (eqv_add_congr (eqv_add_congr (eqv_refl _) (eqv_mul_congr (eqv_refl _) hS1_eq)) hY_eq)
      (eqv_trans (eqv_add_congr p2 (eqv_refl _)) p3)
    have hnn := le_of_eqv_right hpsd hrew
    change (0 : Int) * _ ≤ ((S1 + S2).num * ↑(S1 * S1).den - (S1 * S1).num * ↑(S1 + S2).den) * 1 at hnn
    change (S1 * S1).num * ↑(S1 + S2).den ≤ (S1 + S2).num * ↑(S1 * S1).den
    omega
  have hS1_nn : QRat.zero ≤ S1 := sumList_nonneg (List.finRange N) (fun u _ => hlas.sa1.nonneg u)
  have hS1_num_nn : (0 : Int) ≤ S1.num := by
    change (0 : Int) * (S1.den : Int) ≤ S1.num * 1 at hS1_nn; omega
  have hk := H.hk; have hNk := H.hNk
  by_cases hzero : S1.num = 0
  · change S1.num * ((k - 1 : Nat) : Int) ≤ (((k - 2) * N + 1 : Nat) : Int) * (S1.den : Int)
    rw [hzero, Int.zero_mul]; exact Int.mul_nonneg (by omega) (Int.le_of_lt (den_int_pos S1))
  · have hS1_pos : (0 : Int) < S1.num := by omega
    have hsI : S1.num * S1.num * (S2.den : Int) ≤
        S1.num * (S1.den : Int) * (S2.den : Int) + S2.num * (S1.den : Int) * (S1.den : Int) := by
      change (S1.num * S1.num) * ((S1.den * S2.den : Nat) : Int) ≤
             (S1.num * (S2.den : Int) + S2.num * (S1.den : Int)) * ((S1.den * S1.den : Nat) : Int) at hschur
      simp only [Int.natCast_mul] at hschur
      have hmul : (S1.num * S1.num * (S2.den : Int)) * (S1.den : Int) ≤
          (S1.num * (S1.den : Int) * (S2.den : Int) + S2.num * (S1.den : Int) * (S1.den : Int)) * (S1.den : Int) := by grind
      exact Int.le_of_mul_le_mul_right hmul (den_int_pos S1)
    have hpI : ((k - 1 : Nat) : Int) * S2.num * (S1.den : Int) ≤
        (((k - 2) * (N - 1) : Nat) : Int) * S1.num * (S2.den : Int) := by
      change ((k - 1 : Nat) : Int) * S2.num * ((1 * S1.den : Nat) : Int) ≤
             (((k - 2) * (N - 1) : Nat) : Int) * S1.num * ((1 * S2.den : Nat) : Int) at hpair
      simp only [Nat.one_mul] at hpair; exact hpair
    have hsI_k := Int.mul_le_mul_of_nonneg_left hsI (by omega : (0 : Int) ≤ ((k - 1 : Nat) : Int))
    have hpI_d := Int.mul_le_mul_of_nonneg_right hpI (Int.le_of_lt (den_int_pos S1))
    have hN1 : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by omega
    have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    have hk2 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
    have hadd := Int.add_le_add hsI_k hpI_d
    change S1.num * ((k - 1 : Nat) : Int) ≤ (((k - 2) * N + 1 : Nat) : Int) * (S1.den : Int)
    simp only [Int.natCast_add, Int.natCast_mul] at hadd ⊢
    have hdiff_eq :
        ((((k - 2 : Nat) : Int) * (N : Int) + 1) * (S1.den : Int)) * (S1.num * (S2.den : Int)) -
        (S1.num * ((k - 1 : Nat) : Int)) * (S1.num * (S2.den : Int)) =
        (((k - 1 : Nat) : Int) * (S1.num * (S1.den : Int) * (S2.den : Int) + S2.num * (S1.den : Int) * (S1.den : Int)) +
         (((k - 2 : Nat) : Int) * ((N - 1 : Nat) : Int)) * S1.num * (S2.den : Int) * (S1.den : Int)) -
        (((k - 1 : Nat) : Int) * (S1.num * S1.num * (S2.den : Int)) +
         ((k - 1 : Nat) : Int) * S2.num * (S1.den : Int) * (S1.den : Int)) := by grind
    have hcomb : (S1.num * ((k - 1 : Nat) : Int)) * (S1.num * (S2.den : Int)) ≤
        ((((k - 2 : Nat) : Int) * (N : Int) + 1) * (S1.den : Int)) * (S1.num * (S2.den : Int)) := by omega
    exact Int.le_of_mul_le_mul_right hcomb (Int.mul_pos hS1_pos (den_int_pos S2))

theorem lasserre1_primal_psd_exact {N k : Nat} (H : Design2 N k) :
    let denMu := (k - 1) * N
    let hden : 0 < denMu := Nat.mul_pos (by have := H.hk; omega) (by have := H.hNk; have := H.hk; omega)
    let mu := QRat.mkPos (((k - 2) * N + 1 : Nat) : Int) denMu hden
    let y0 := QRat.mkPos (((k - 2) * ((k - 2) * N + 1) : Nat) : Int) ((k - 1) * denMu)
                (Nat.mul_pos (by have := H.hk; omega) hden)
    let x : Fin N → QRat := fun _ => mu
    let y : Fin N → Fin N → QRat := fun u v => if u = v then mu else y0
    Lasserre1Feasible H x y ∧ sumFin x ≈q valLasserre1 N k H.hk := by
  intro denMu hden mu y0 x y
  have hk := H.hk; have hNk := H.hNk
  have hNpos : 0 < N := by omega
  have hdenI : (denMu : Int) = ((k - 1 : Nat) : Int) * (N : Int) := by exact_mod_cast (rfl : denMu = (k - 1) * N)
  have hk1_int : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  have hk2_int : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
  have hmu_sub_y0_nn : QRat.zero ≤ mu - y0 := by
    change (0 : Int) * _ ≤
      ((((k - 2) * N + 1 : Nat) : Int) * (((k - 1) * denMu : Nat) : Int) -
       (((k - 2) * ((k - 2) * N + 1) : Nat) : Int) * (denMu : Int)) * 1
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.zero_mul, Int.mul_one]
    have hval : (((k - 2 : Nat) : Int) * (N : Int) + 1) * (((k - 1 : Nat) : Int) * (denMu : Int)) -
        ((k - 2 : Nat) : Int) * (((k - 2 : Nat) : Int) * (N : Int) + 1) * (denMu : Int) =
        (((k - 2 : Nat) : Int) * (N : Int) + 1) * (denMu : Int) := by grind
    have hnn : (0 : Int) ≤ (((k - 2 : Nat) : Int) * (N : Int) + 1) * (denMu : Int) :=
      Int.mul_nonneg (by have : 0 ≤ (k - 2) * N := Nat.zero_le _; omega) (by omega)
    omega
  have hschur_id : (mu - y0) + QRat.ofNat N * y0 ≈q QRat.ofNat N * (mu * mu) := by
    unfold QRat.eqv
    change (((((k - 2) * N + 1 : Nat) : Int) * (((k - 1) * denMu : Nat) : Int) -
             (((k - 2) * ((k - 2) * N + 1) : Nat) : Int) * (denMu : Int)) * ((1 * ((k - 1) * denMu) : Nat) : Int) +
            ((N : Int) * (((k - 2) * ((k - 2) * N + 1) : Nat) : Int)) * ((denMu * ((k - 1) * denMu) : Nat) : Int)) *
           ((1 * (denMu * denMu) : Nat) : Int) =
           ((N : Int) * ((((k - 2) * N + 1 : Nat) : Int) * (((k - 2) * N + 1 : Nat) : Int))) *
           (((denMu * ((k - 1) * denMu)) * (1 * ((k - 1) * denMu)) : Nat) : Int)
    simp only [Nat.one_mul, Int.natCast_mul, Int.natCast_add]; grind
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _; change (0 : Int) * (denMu : Int) ≤ (((k - 2) * N + 1 : Nat) : Int) * 1; omega
  · intro _; change (((k - 2) * N + 1 : Nat) : Int) * 1 ≤ 1 * (denMu : Int)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
    have hdiff : (denMu : Int) - (((k - 2 : Nat) : Int) * (N : Int) + 1) = (N : Int) - 1 := by grind
    omega
  · intro e he
    have hc := sumList_const e mu; rw [H.edge_len e he] at hc
    refine le_of_eqv_left hc ?_
    change ((k : Int) * (((k - 2) * N + 1 : Nat) : Int)) * 1 ≤ ((k - 1 : Nat) : Int) * ((1 * denMu : Nat) : Int)
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    have hdiff : ((k - 1 : Nat) : Int) * (denMu : Int) - (k : Int) * (((k - 2 : Nat) : Int) * (N : Int) + 1) =
        (N : Int) - (k : Int) := by grind
    omega
  · intro u v; dsimp only [y]; split <;> split <;> first | exact eqv_refl _ | omega
  · intro u; dsimp only [y, x]; simp only [ite_true]; exact eqv_refl _
  · intro e he u hu
    have hcongr := sumList_congr (e.filter (fun v => v != u)) (fun v hv => by
      have hne : v ≠ u := by simpa [bne_iff_ne] using (List.mem_filter.mp hv).2
      change (if u = v then mu else y0) ≈q y0
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h.symm))]; exact eqv_refl _)
    have hc := sumList_const (e.filter (fun v => v != u)) y0
    have hflen : (e.filter (fun v => v != u)).length = k - 1 := by
      have := filter_bne_length e u (H.edge_nodup e he) hu; have := H.edge_len e he; omega
    rw [hflen] at hc
    refine le_of_eqv_left (eqv_trans hcongr hc) ?_
    change ((k - 1 : Nat) : Int) * (((k - 2) * ((k - 2) * N + 1) : Nat) : Int) * ((1 * denMu : Nat) : Int) ≤
           ((k - 2 : Nat) : Int) * (((k - 2) * N + 1 : Nat) : Int) * ((1 * ((k - 1) * denMu) : Nat) : Int)
    simp only [Nat.one_mul, Int.natCast_mul]; grind
  · -- Exact rational SOS proof of PSD moment matrix for ALL test vectors `(c0, c)`!
    intro c0 c
    let Sc := sumFin c
    let Ssq := sumFin (fun u => c u * c u)
    have hL1 : sumFin (fun u => c u * mu) ≈q mu * Sc :=
      eqv_trans (sumList_congr (List.finRange N) (fun u _ => mul_comm_eqv (c u) mu))
        (sumList_mul_left (List.finRange N) mu c)
    have hL2 : sumFin (fun u => sumFin (fun v => c u * c v * y u v)) ≈q
        (mu - y0) * Ssq + y0 * (Sc * Sc) := by
      have hrow : ∀ u : Fin N, sumFin (fun v => c u * c v * y u v) ≈q
          (mu - y0) * (c u * c u) + (y0 * c u) * Sc := by
        intro u
        have p1 : sumFin (fun v => c u * c v * y u v) ≈q
            sumFin (fun v => (if u = v then (mu - y0) * (c u * c u) else QRat.zero) + (y0 * c u) * c v) :=
          sumList_congr (List.finRange N) (fun v _ => by
            by_cases h : u = v
            · subst h; simp only [ite_true, y]
              unfold QRat.eqv
              change ((c u).num * (c u).num * mu.num) *
                     ↑(mu.den * y0.den * ((c u).den * (c u).den) * (y0.den * (c u).den * (c u).den)) =
                     (((mu.num * ↑y0.den - y0.num * ↑mu.den) * ((c u).num * (c u).num)) * ↑(y0.den * (c u).den * (c u).den) +
                      (y0.num * (c u).num * (c u).num) * ↑(mu.den * y0.den * ((c u).den * (c u).den))) *
                     ↑((c u).den * (c u).den * mu.den)
              simp only [Int.natCast_mul]; grind
            · simp only [ite_eq_right_iff.mpr (fun heq => False.elim (h heq)), y]
              exact eqv_symm (eqv_trans (zero_add_eqv _) (eqv_trans (mul_assoc_eqv y0 (c u) (c v)) (mul_comm_eqv y0 _))))
        exact eqv_trans p1 (eqv_trans (sumList_add (List.finRange N) _ _)
          (eqv_add_congr (sumFin_delta u ((mu - y0) * (c u * c u))) (sumList_mul_left (List.finRange N) (y0 * c u) c)))
      have htot := eqv_trans (sumList_congr (List.finRange N) (fun u _ => hrow u)) (sumList_add (List.finRange N) _ _)
      have hm1 := sumList_mul_left (List.finRange N) (mu - y0) (fun u => c u * c u)
      have hm2 : sumList (List.finRange N) (fun u => (y0 * c u) * Sc) ≈q y0 * (Sc * Sc) :=
        eqv_trans (sumList_congr (List.finRange N) (fun u _ => eqv_trans (mul_comm_eqv (y0 * c u) Sc) (eqv_symm (mul_assoc_eqv Sc y0 (c u)))))
          (eqv_trans (sumList_mul_left (List.finRange N) (Sc * y0) c)
            (eqv_trans (eqv_mul_congr (mul_comm_eqv Sc y0) (eqv_refl Sc)) (mul_assoc_eqv y0 Sc Sc)))
      exact eqv_trans htot (eqv_add_congr hm1 hm2)
    have hcs : Sc * Sc ≤ QRat.ofNat N * Ssq := by
      have hraw := cauchy_schwarz_list (List.finRange N) c; rw [List.length_finRange] at hraw; exact hraw
    have hNnn : QRat.zero ≤ QRat.ofNat N := by change (0 : Int) * 1 ≤ (N : Int) * 1; omega
    have hterm1 := qrat_mul_nonneg hNnn (QRat.sq_nonneg (c0 + mu * Sc))
    have hdiff_nn : QRat.zero ≤ QRat.ofNat N * Ssq - Sc * Sc := by
      have h1 : (Sc * Sc).num * ((QRat.ofNat N * Ssq).den : Int) ≤
          (QRat.ofNat N * Ssq).num * ((Sc * Sc).den : Int) := hcs
      change (0 : Int) * (((QRat.ofNat N * Ssq).den * (Sc * Sc).den : Nat) : Int) ≤
             ((QRat.ofNat N * Ssq).num * ((Sc * Sc).den : Int) - (Sc * Sc).num * ((QRat.ofNat N * Ssq).den : Int)) * 1
      omega
    have hterm2 := qrat_mul_nonneg hmu_sub_y0_nn hdiff_nn
    have hsos_nn := le_of_eqv_left (eqv_symm (add_zero_eqv QRat.zero)) (add_le_add hterm1 hterm2)
    -- Exact algebraic identity: `N * (c0 + mu*Sc)^2 + (mu - y0) * (N * Ssq - Sc^2) ≈ N * (c0^2 + 2 c0 mu Sc + (mu - y0) Ssq + y0 Sc^2)`
    have hN_qform : QRat.ofNat N * ((c0 + mu * Sc) * (c0 + mu * Sc)) +
        (mu - y0) * (QRat.ofNat N * Ssq - Sc * Sc) ≈q
        QRat.ofNat N * (c0 * c0 + (QRat.ofNat 2 * c0) * (mu * Sc) + ((mu - y0) * Ssq + y0 * (Sc * Sc))) := by
      have hsq_exp : (c0 + mu * Sc) * (c0 + mu * Sc) ≈q
          c0 * c0 + (QRat.ofNat 2 * c0) * (mu * Sc) + (mu * mu) * (Sc * Sc) := by
        have p4 : c0 * (mu * Sc) + (mu * Sc) * c0 ≈q (QRat.ofNat 2 * c0) * (mu * Sc) := by
          unfold QRat.eqv
          change (c0.num * (mu * Sc).num * ↑((mu * Sc).den * c0.den) +
                  (mu * Sc).num * c0.num * ↑(c0.den * (mu * Sc).den)) * ↑(1 * c0.den * (mu * Sc).den) =
                 (2 * c0.num * (mu * Sc).num) * ↑(c0.den * (mu * Sc).den * ((mu * Sc).den * c0.den))
          simp only [Nat.one_mul, Int.natCast_mul]; grind
        have p5 : (mu * Sc) * (mu * Sc) ≈q (mu * mu) * (Sc * Sc) := by
          unfold QRat.eqv
          change ((mu.num * Sc.num) * (mu.num * Sc.num)) * ↑(mu.den * mu.den * (Sc.den * Sc.den)) =
                 ((mu.num * mu.num) * (Sc.num * Sc.num)) * ↑(mu.den * Sc.den * (mu.den * Sc.den))
          simp only [Int.natCast_mul]; grind
        have reassoc : ∀ a b c d : QRat, (a + b) + (c + d) ≈q (a + (b + c)) + d := fun a b c d =>
          eqv_trans (eqv_symm (add_assoc_eqv (a + b) c d)) (eqv_add_congr (add_assoc_eqv a b c) (eqv_refl d))
        exact eqv_trans (qrat_add_mul_eqv c0 (mu * Sc) (c0 + mu * Sc))
          (eqv_trans (eqv_add_congr (mul_add_eqv c0 c0 (mu * Sc)) (mul_add_eqv (mu * Sc) c0 (mu * Sc)))
            (eqv_trans (reassoc _ _ _ _) (eqv_add_congr (eqv_add_congr (eqv_refl _) p4) p5)))
      have hsc_combine : (QRat.ofNat N * (mu * mu)) * (Sc * Sc) + (mu - y0) * (QRat.ofNat N * Ssq - Sc * Sc) ≈q
          QRat.ofNat N * ((mu - y0) * Ssq + y0 * (Sc * Sc)) := by
        have e1 := eqv_mul_congr (eqv_symm hschur_id) (eqv_refl (Sc * Sc))
        have e2 := qrat_add_mul_eqv (mu - y0) (QRat.ofNat N * y0) (Sc * Sc)
        have e3 := mul_sub_eqv (mu - y0) (QRat.ofNat N * Ssq) (Sc * Sc)
        have hcancel_t : ∀ p q r : QRat, (p + q) + (r - p) ≈q r + q := by
          intro p q r; unfold QRat.eqv
          change ((p.num * ↑q.den + q.num * ↑p.den) * ↑(r.den * p.den) +
                  (r.num * ↑p.den - p.num * ↑r.den) * ↑(p.den * q.den)) * ↑(r.den * q.den) =
                 (r.num * ↑q.den + q.num * ↑r.den) * ↑(p.den * q.den * (r.den * p.den))
          simp only [Int.natCast_mul]; grind
        have e4 := eqv_trans (eqv_add_congr (eqv_trans e1 e2) e3) (hcancel_t _ _ _)
        have q1 : (mu - y0) * (QRat.ofNat N * Ssq) ≈q QRat.ofNat N * ((mu - y0) * Ssq) :=
          eqv_trans (eqv_symm (mul_assoc_eqv (mu - y0) (QRat.ofNat N) Ssq))
            (eqv_trans (eqv_mul_congr (mul_comm_eqv (mu - y0) (QRat.ofNat N)) (eqv_refl Ssq))
              (mul_assoc_eqv (QRat.ofNat N) (mu - y0) Ssq))
        exact eqv_trans e4 (eqv_trans (eqv_add_congr q1 (mul_assoc_eqv (QRat.ofNat N) y0 (Sc * Sc)))
          (eqv_symm (mul_add_eqv _ _ _)))
      have step1 := eqv_mul_congr (eqv_refl (QRat.ofNat N)) hsq_exp
      have step2 := mul_add_eqv (QRat.ofNat N) (c0 * c0 + (QRat.ofNat 2 * c0) * (mu * Sc)) ((mu * mu) * (Sc * Sc))
      have step3 := eqv_symm (mul_assoc_eqv (QRat.ofNat N) (mu * mu) (Sc * Sc))
      have step4 := add_assoc_eqv (QRat.ofNat N * (c0 * c0 + (QRat.ofNat 2 * c0) * (mu * Sc)))
        ((QRat.ofNat N * (mu * mu)) * (Sc * Sc)) ((mu - y0) * (QRat.ofNat N * Ssq - Sc * Sc))
      have step5 := eqv_symm (mul_add_eqv (QRat.ofNat N)
        (c0 * c0 + (QRat.ofNat 2 * c0) * (mu * Sc)) ((mu - y0) * Ssq + y0 * (Sc * Sc)))
      exact eqv_trans (eqv_add_congr (eqv_trans step1 (eqv_trans step2 (eqv_add_congr (eqv_refl _) step3))) (eqv_refl _))
        (eqv_trans step4 (eqv_trans (eqv_add_congr (eqv_refl _) hsc_combine) step5))
    have hN_nn := le_of_eqv_right hsos_nn hN_qform
    have hz0 : QRat.ofNat N * QRat.zero ≈q QRat.zero := by
      unfold QRat.eqv; change ((N : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
    have hq_nn := qrat_le_of_nat_mul_le hNpos (le_of_eqv_left hz0 hN_nn)
    exact le_of_eqv_right hq_nn (eqv_add_congr (eqv_add_congr (eqv_refl _)
      (eqv_mul_congr (eqv_refl _) (eqv_symm hL1))) (eqv_symm hL2))
  · unfold sumFin
    have hc := sumList_const (List.finRange N) mu; rw [List.length_finRange] at hc
    refine eqv_trans hc ?_
    unfold QRat.eqv valLasserre1
    change ((N : Int) * (((k - 2) * N + 1 : Nat) : Int)) * ((k - 1 : Nat) : Int) =
           (((k - 2) * N + 1 : Nat) : Int) * ((1 * denMu : Nat) : Int)
    simp only [Nat.one_mul]; grind

/-! ## Section 3: Universal Numerator-1 Gap Identity, Strict 3-Level Separation & Barrier -/

theorem universal_numerator_one_gap_identity (k : Nat) (hk : 3 ≤ k) :
    let D := k * k - k + 1
    let hD : 0 < D := by have : k ≤ k * k := Nat.le_mul_self k; omega
    let hk1 : 0 < k - 1 := by omega
    QRat.mkPos (((k - 1) * (k - 1) : Nat) : Int) D hD -
      QRat.mkPos ((k - 2 : Nat) : Int) (k - 1) hk1 ≈q
    QRat.mkPos 1 ((k - 1) * D) (Nat.mul_pos hk1 hD) := by
  intro D hD hk1
  have hD_int : (D : Int) = (k : Int) * (k : Int) - (k : Int) + 1 := by
    have : k ≤ k * k := Nat.le_mul_self k; omega
  have hk1_int : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  have hk2_int : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
  unfold QRat.eqv
  change ((((k - 1) * (k - 1) : Nat) : Int) * ((k - 1 : Nat) : Int) - ((k - 2 : Nat) : Int) * (D : Int)) *
         (((k - 1) * D : Nat) : Int) =
         1 * ((D * (k - 1) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem strict_three_level_separation (N k : Nat) (hk : 3 ≤ k) (hN : k * k - k + 1 < N) :
    valLasserre1 N k hk < valSA2 N k hk ∧ valSA2 N k hk < valSA1 N k hk := by
  have hk2 : k ≤ k * k := Nat.le_mul_self k
  have hD_int : ((k * k - k + 1 : Nat) : Int) = (k : Int) * (k : Int) - (k : Int) + 1 := by omega
  have hk1_int : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  have hk2_int : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
  constructor
  · change (((k - 2) * N + 1 : Nat) : Int) * ((k * k - k + 1 : Nat) : Int) <
           (((k - 1) * (k - 1) * N : Nat) : Int) * ((k - 1 : Nat) : Int)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    have hdiff : ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (N : Int) * ((k - 1 : Nat) : Int) -
        (((k - 2 : Nat) : Int) * (N : Int) + 1) * (((k * k - k : Nat) : Int) + 1) =
        (N : Int) - (((k * k - k : Nat) : Int) + 1) := by
      have : ((k * k - k : Nat) : Int) + 1 = ((k * k - k + 1 : Nat) : Int) := by omega
      grind
    have hN' : (((k * k - k : Nat) : Int) + 1) < (N : Int) := by omega
    omega
  · change (((k - 1) * (k - 1) * N : Nat) : Int) * (k : Int) <
           (((k - 1) * N : Nat) : Int) * ((k * k - k + 1 : Nat) : Int)
    simp only [Int.natCast_mul]
    have hdiff : ((k - 1 : Nat) : Int) * (N : Int) * ((k * k - k + 1 : Nat) : Int) -
        ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) * (N : Int) * (k : Int) =
        ((k - 1 : Nat) : Int) * (N : Int) := by grind
    have hpos : (0 : Int) < ((k - 1 : Nat) : Int) * (N : Int) := Int.mul_pos (by omega) (by omega)
    omega

theorem constant_density_integrality_gap_barrier (N k : Nat) (hk : 3 ≤ k) :
    QRat.mkPos ((k - 2 : Nat) : Int) (k - 1) (by omega) * QRat.ofNat N < valLasserre1 N k hk ∧
    QRat.mkPos 1 2 (by omega) * QRat.ofNat N < valLasserre1 N k hk := by
  have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  have hk2 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
  constructor
  · change (((k - 2 : Nat) : Int) * (N : Int)) * ((k - 1 : Nat) : Int) <
           (((k - 2) * N + 1 : Nat) : Int) * (((k - 1) * 1 : Nat) : Int)
    simp only [Nat.mul_one, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    have hdiff : (((k - 2 : Nat) : Int) * (N : Int) + 1) * ((k - 1 : Nat) : Int) -
        ((k - 2 : Nat) : Int) * (N : Int) * ((k - 1 : Nat) : Int) = ((k - 1 : Nat) : Int) := by grind
    omega
  · change (1 * (N : Int)) * ((k - 1 : Nat) : Int) <
           (((k - 2) * N + 1 : Nat) : Int) * ((2 * 1 : Nat) : Int)
    simp only [Nat.mul_one, Int.one_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    have hdiff : (((k - 2 : Nat) : Int) * (N : Int) + 1) * 2 - (N : Int) * ((k - 1 : Nat) : Int) =
        ((k - 3 : Nat) : Int) * (N : Int) + 2 := by
      have hk3 : ((k - 3 : Nat) : Int) = (k : Int) - 3 := by omega
      grind
    have hnn : (0 : Int) ≤ ((k - 3 : Nat) : Int) * (N : Int) := Int.mul_nonneg (by omega) (by omega)
    omega

/-! ## Section 4: Concrete Finite-Field Instantiations & All-Prime Integrality Gap -/

theorem separation_F3_sq_3ap :
    valLasserre1 9 3 (by omega) ≈q QRat.ofNat 5 ∧
    valSA2 9 3 (by omega) ≈q QRat.mkPos 36 7 (by omega) ∧
    valSA1 9 3 (by omega) ≈q QRat.ofNat 6 ∧
    QRat.ofNat 4 < valLasserre1 9 3 (by omega) ∧
    valLasserre1 9 3 (by omega) < valSA2 9 3 (by omega) ∧
    valSA2 9 3 (by omega) < valSA1 9 3 (by omega) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact (strict_three_level_separation 9 3 (by omega) (by omega)).1
  · exact (strict_three_level_separation 9 3 (by omega) (by omega)).2

theorem separation_F5_sq_4ap :
    valLasserre1 25 4 (by omega) ≈q QRat.ofNat 17 ∧
    valSA2 25 4 (by omega) ≈q QRat.mkPos 225 13 (by omega) ∧
    valSA1 25 4 (by omega) ≈q QRat.mkPos 75 4 (by omega) ∧
    QRat.ofNat 13 < valLasserre1 25 4 (by omega) ∧
    valLasserre1 25 4 (by omega) < valSA2 25 4 (by omega) ∧
    valSA2 25 4 (by omega) < valSA1 25 4 (by omega) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact (strict_three_level_separation 25 4 (by omega) (by omega)).1
  · exact (strict_three_level_separation 25 4 (by omega) (by omega)).2

theorem separation_F7_sq_5ap :
    valLasserre1 49 5 (by omega) ≈q QRat.ofNat 37 ∧
    valSA2 49 5 (by omega) ≈q QRat.mkPos 112 3 (by omega) ∧
    valSA1 49 5 (by omega) ≈q QRat.mkPos 196 5 (by omega) ∧
    valLasserre1 49 5 (by omega) < valSA2 49 5 (by omega) ∧
    valSA2 49 5 (by omega) < valSA1 49 5 (by omega) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · exact (strict_three_level_separation 49 5 (by omega) (by omega)).1
  · exact (strict_three_level_separation 49 5 (by omega) (by omega)).2

/-- Universal all-prime `p ≥ 5` strict integrality gap on `F_p^2` for `(p - 1)`-AP:
    the exact combinatorial pencil bound `1 + (p + 1)(p - 3) = p^2 - 2p - 2` is STRICTLY
    below `Lasserre_1(p^2, p - 1)` for EVERY `p ≥ 5`! -/
theorem all_prime_fp2_pm1_ap_strict_gap (p : Nat) (hp : 5 ≤ p) :
    QRat.ofNat (1 + (p + 1) * (p - 3)) < valLasserre1 (p * p) (p - 1) (by omega) := by
  change ((1 + (p + 1) * (p - 3) : Nat) : Int) * ((p - 1 - 1 : Nat) : Int) <
         (((p - 1 - 2) * (p * p) + 1 : Nat) : Int) * 1
  have hp1 : ((p - 1 - 1 : Nat) : Int) = (p : Int) - 2 := by omega
  have hp2 : ((p - 1 - 2 : Nat) : Int) = (p : Int) - 3 := by omega
  have hp3 : ((p - 3 : Nat) : Int) = (p : Int) - 3 := by omega
  have hsq : 2 * (p : Int) + 3 < (p : Int) * (p : Int) := by
    have : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp; omega
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.mul_one]
  have hdiff : (((p - 1 - 2 : Nat) : Int) * ((p : Int) * (p : Int)) + 1) -
      (1 + ((p : Int) + 1) * ((p - 3 : Nat) : Int)) * ((p - 1 - 1 : Nat) : Int) =
      (p : Int) * (p : Int) - (2 * (p : Int) + 3) := by grind
  omega

end Wave8Crowns.SheraliAdamsLasserre
