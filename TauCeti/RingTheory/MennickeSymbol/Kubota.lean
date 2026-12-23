/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.OrientedRel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
public import TauCeti.RingTheory.MennickeSymbol.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Transvection
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Kubota's homomorphism

Let `A` be a Dedekind domain, `I` an ideal of `A` and `s` a Mennicke symbol on `W(A, I)` with
values in an arbitrary group `C`, written `s (a, b) = [b/a]`. This file proves the theorem of
Kubota and of Bass, Milnor and Serre that

`κ : GL₂(A, I) → C`, `κ [[a, b], [c, d]] = [b/a]`

is a group homomorphism, where `GL₂(A, I)` is the principal congruence subgroup of level `I`. Its
restriction to `SL₂(A, I)` has the same image, and so has its restriction to every principal
congruence subgroup of nonzero level `J ≤ I`. Thus the kernel of `κ` contains no such congruence
subgroup unless `s` is trivial: a nontrivial Mennicke symbol gives a subgroup of `SL₂(A)` which is
not a congruence subgroup.

The homomorphism `κ` inverts under transposition, kills the matrices of `GL₂(A, I)` which are
triangular, is invariant under conjugation by elementary and by diagonal matrices of `GL₂(A)`, and
takes equal values on matrices in oriented relation. These are the hypotheses under which Bass,
Milnor and Serre extend a homomorphism from `GLₙ(A, I)` to `GLₙ₊₁(A, I)`.

## The proof

For `g = [[a, b], [c, d]]` and `g' = [[a', b'], [c', d']]` write `(p, r)` for the first row of
`g g'`, so that `p = a a' + b c'` and `r a' = b' p + b det g'`.

* If `a' ≡ p ≡ 1` modulo some `q ∈ I` and `a'` is coprime to `b`, then `[r/p] = [b/a] [b'/a']`
  follows from the second identity, Lam's identity `[b/(a a')] = [b/a] [b/a']` and the reciprocity
  `[a' q/p] = [p q/a']`.
* The value `[b/a]` does not change when `g` is multiplied on the left by a matrix `e k e⁻¹`, for
  `k` an elementary matrix at level `I` and `e` a product of elementary matrices over `A`. Since the
  quotients of `A` by nonzero ideals have stable range one, such multiplications suffice to arrange
  the hypotheses of the first step when `a' ≠ 0`, with `q = a' - 1` when `a' ≠ 1`: the first makes
  `p ≡ 1` modulo `q`, and the second adds a multiple of `q` times the second row of `g` to the first
  one, which keeps `p ≡ 1` and makes `b` coprime to `a'`.
* If `a' = 0`, then `I = A`, and `g'` is first replaced by its product on the right with the
  elementary matrix `e₁₀(1)`. This changes neither symbol, and the new upper-left entry is
  `b' ≠ 0`.

Bass, Milnor and Serre also start from a product formula under coprimality. They reduce to it by
passing to a deeper principal level; here the level is kept, and row operations on `g` arrange
`p ≡ 1` and the coprimality of `b` and `a'`.

## Main definitions

* `Ideal.IsMennickeSymbol.kubotaGL`, `Ideal.IsMennickeSymbol.kubotaSL`: Kubota's homomorphism on
  `GL₂(A, I)` and on `SL₂(A, I)`.

## Main results

* `Ideal.IsMennickeSymbol.map_ofGL_mul`: the value of a Mennicke symbol on first rows is
  multiplicative (Bass–Milnor–Serre, Theorem 6.1).
* `Ideal.IsMennickeSymbol.kubotaGL_unop_transpose`: `κ gᵀ = (κ g)⁻¹`.
* `Ideal.IsMennickeSymbol.kubotaGL_eq_one_of_apply_zero_one`,
  `Ideal.IsMennickeSymbol.kubotaGL_eq_one_of_apply_one_zero`: `κ` kills triangular matrices.
* `Ideal.IsMennickeSymbol.kubotaGL_conj_of_mem_elementarySubgroup`,
  `Ideal.IsMennickeSymbol.kubotaGL_conj_diagonal`: conjugation invariance.
* `Ideal.IsMennickeSymbol.kubotaGL_eq_of_orientedRel`: invariance under the oriented relation.
* `Ideal.IsMennickeSymbol.kubotaGL_eq_of_coe_eq_map`: naturality in the ring and the ideal.
* `Ideal.IsMennickeSymbol.coe_range_kubotaGL`, `Ideal.IsMennickeSymbol.coe_range_kubotaSL`: the
  image of `κ` is the set of values of the symbol, the same on `GL₂(A, I)` and on `SL₂(A, I)`.
* `Ideal.MennickeGroup.kubotaSL_surjective`: `SL₂(A, I)` maps onto the universal Mennicke group.
* `Ideal.IsMennickeSymbol.range_kubotaSL_comp_inclusion`: the image does not change on passing to a
  deeper nonzero level.
* `Ideal.IsMennickeSymbol.eq_one_of_ker_map_le_map_ker_kubotaSL`: a symbol whose homomorphism
  kills a principal congruence subgroup of nonzero level is trivial.

## References

* T. Kubota, *Ein arithmetischer Satz über eine Matrizengruppe*, J. reine angew. Math. 222 (1966),
  55–57.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §6, Theorem 6.1,
  pp. 103–105.

The names `kubotaGL` and `kubotaSL`, and the form of the statements on the image, follow
TauCeti#49978, an earlier formalization of this theorem.
-/

public section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open Ideal.MennickePair TauCeti

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A} {C : Type*} [Group C] {s : MennickePair I → C}

namespace IsMennickeSymbol

/-! ### Changes of a matrix which preserve the value of a symbol -/

/-- The first row of `g e₁₀(c)`, and the first row of `g e₀₁(c)` when `c ∈ I`, has the same symbol
as the first row of `g`. -/
private theorem map_ofGL_mul_transvectionUnit (hs : IsMennickeSymbol s)
    (g k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {i j : Fin 2}
    (hij : i ≠ j) {c : A} (hk : (k : GL (Fin 2) A) = transvectionUnit hij c) :
    s (ofGL (g * k)) = s (ofGL g) := by
  have hkI := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 k.property i j
  rw [hk, coe_transvectionUnit_apply_same, Matrix.one_apply_ne hij, sub_zero] at hkI
  have hent (l : Fin 2) : ((g * k : _) : GL (Fin 2) A) 0 l =
      (g : GL (Fin 2) A) 0 l + if l = j then (g : GL (Fin 2) A) 0 i * c else 0 := by
    rw [Subgroup.coe_mul, hk, coe_mul_transvectionUnit_apply]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  · refine hs.map_eq_of_snd_eq (t := c) ?_ hkI ?_
    · rw [ofGL_fst, hent, ofGL_fst, ite_eq_right zero_ne_one, add_zero]
    · rw [ofGL_snd, hent, ofGL_snd, ofGL_fst, ite_eq_left rfl, mul_comm]
  · refine hs.map_eq_of_fst_eq c ?_ ?_
    · rw [ofGL_fst, hent, ofGL_fst, ofGL_snd, ite_eq_left rfl, mul_comm]
    · rw [ofGL_snd, hent, ofGL_snd, ite_eq_right one_ne_zero, add_zero]

/-- Over a Dedekind domain, the symbol of the first row of `[[a, b], [c, d]]` is the symbol of the
pair `(d, c)`. -/
private theorem exists_map_ofGL_eq [IsDedekindDomain A] (hs : IsMennickeSymbol s)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    ∃ p : MennickePair I, p.fst = (g : GL (Fin 2) A) 1 1 ∧ p.snd = (g : GL (Fin 2) A) 1 0 ∧
      s (ofGL g) = s p :=
  have hg := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property
  let p : MennickePair I := ⟨(g : GL (Fin 2) A) 1 1, (g : GL (Fin 2) A) 1 0, by simpa using hg 1 1,
    by simpa using hg 1 0, (GeneralLinearGroup.isCoprime_row _ 1).symm⟩
  ⟨p, rfl, rfl, hs.map_ofGL_eq_of_row_one g rfl rfl⟩

/-- Conjugation by an elementary matrix over `A` preserves the symbol of the first row. -/
private theorem map_ofGL_conj [IsDedekindDomain A] (hs : IsMennickeSymbol s) {e : GL (Fin 2) A}
    (he : e ∈ elementarySubgroup (Fin 2) A)
    (x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin 2) A) = e * x * e⁻¹) : s (ofGL x') = s (ofGL x) := by
  suffices H : ∀ x : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      s (ofGL (MulAut.conjNormal e x)) = s (ofGL x) by
    rw [← H x]
    exact congrArg _ (congrArg _ (Subtype.ext (by simpa using hx')))
  clear hx' x x'
  rw [elementarySubgroup_def] at he
  induction he using Subgroup.closure_induction with
  | mem e he =>
    obtain ⟨i, j, hij, c, rfl⟩ := he
    intro x
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · -- The second row `(c', d')` of the conjugate is `(c', d - c c')`.
      obtain ⟨p, hp₁, hp₀, hp⟩ := hs.exists_map_ofGL_eq x
      obtain ⟨q, hq₁, hq₀, hq⟩ :=
        hs.exists_map_ofGL_eq (MulAut.conjNormal (transvectionUnit hij c) x)
      rw [hp, hq]
      refine hs.map_eq_of_fst_eq (-c) ?_ ?_
      · rw [hq₁, hp₁, hp₀, MulAut.conjNormal_apply, transvectionUnit_inv,
          coe_mul_transvectionUnit_apply, ite_eq_left rfl, Units.val_mul, coe_transvectionUnit,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ one_ne_zero,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ one_ne_zero, mul_comm]
      · rw [hq₀, hp₀, MulAut.conjNormal_apply, transvectionUnit_inv,
          coe_mul_transvectionUnit_apply, ite_eq_right zero_ne_one, add_zero, Units.val_mul,
          coe_transvectionUnit, Matrix.transvection_mul_apply_of_ne _ _ _ _ one_ne_zero]
    · refine hs.map_eq_of_fst_eq (-c) ?_ ?_
      · rw [ofGL_fst, ofGL_fst, ofGL_snd, MulAut.conjNormal_apply, transvectionUnit_inv,
          coe_mul_transvectionUnit_apply, ite_eq_left rfl, Units.val_mul, coe_transvectionUnit,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ zero_ne_one,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ zero_ne_one, mul_comm]
      · rw [ofGL_snd, ofGL_snd, MulAut.conjNormal_apply, transvectionUnit_inv,
          coe_mul_transvectionUnit_apply, ite_eq_right one_ne_zero, add_zero, Units.val_mul,
          coe_transvectionUnit, Matrix.transvection_mul_apply_of_ne _ _ _ _ zero_ne_one]
  | one => simp
  | mul e e' _ _ h h' => intro x; rw [_root_.map_mul, MulAut.mul_apply, h, h']
  | inv e _ h => intro x; rw [← h, ← MulAut.mul_apply, ← _root_.map_mul, mul_inv_cancel,
      _root_.map_one, MulAut.one_apply]

/-- Left multiplication by a conjugate `e k e⁻¹`, for `k` an elementary matrix at level `I` and `e`
an elementary matrix over `A`, preserves the symbol of the first row. -/
private theorem map_ofGL_conj_transvectionUnit_mul [IsDedekindDomain A] (hs : IsMennickeSymbol s)
    {e : GL (Fin 2) A} (he : e ∈ elementarySubgroup (Fin 2) A) {i j : Fin 2} (hij : i ≠ j) {c : A}
    (y x : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hy : (y : GL (Fin 2) A) = e * transvectionUnit hij c * e⁻¹) :
    s (ofGL (y * x)) = s (ofGL x) := by
  let k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨transvectionUnit hij c, by
      simpa [hy, mul_assoc] using (MonoidHom.normal_ker _).conj_mem _ y.property e⁻¹⟩
  let z := MulAut.conjNormal e⁻¹ x
  have hk := transvectionUnit_mem_elementarySubgroup hij c
  -- `y x = e (k z) e⁻¹`, and `k z = k (z k) k⁻¹`.
  rw [hs.map_ofGL_conj he (k * z) (y * x) (by simp only [k, z, hy,
      Subgroup.coe_mul, MulAut.conjNormal_apply]; group),
    hs.map_ofGL_conj hk (z * k) (k * z) (by simp only [k, Subgroup.coe_mul]; group),
    hs.map_ofGL_mul_transvectionUnit z k hij rfl]
  exact hs.map_ofGL_conj (inv_mem he) x z (by simp [z])

/-- A matrix `h` of `GL₂(A, I)` can be multiplied on the left, without changing the symbols of
first rows, so that its upper-left entry becomes congruent to `1` modulo a given `q ≠ 0`. -/
private theorem exists_mul_apply_zero_zero_modEq_one [IsDedekindDomain A]
    (hs : IsMennickeSymbol s) {q : A} (hq : q ≠ 0)
    (h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    ∃ y : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (∀ x, s (ofGL (y * x)) = s (ofGL x)) ∧ q ∣ ((y * h : _) : GL (Fin 2) A) 0 0 - 1 := by
  -- With `m = c + z a` invertible modulo `q`, say `w m ≡ 1`, add `-(a - 1) w` times the row
  -- `(c + z a, d + z b)` to the first row `(a, b)` of `h`.
  obtain ⟨z, w, v, hwv⟩ := (GeneralLinearGroup.isCoprime_col (h : GL (Fin 2) A)
    0).symm.exists_isCoprime_add_mul hq
  have ha : (h : GL (Fin 2) A) 0 0 - 1 ∈ I := by simpa using (ofGL h).fst_sub_one_mem
  have ht : -((h : GL (Fin 2) A) 0 0 - 1) * w ∈ I := I.mul_mem_right _ (I.neg_mem ha)
  let e := transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (-z)
  let k := transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (-((h : GL (Fin 2) A) 0 0 - 1) * w)
  refine ⟨⟨e * k * e⁻¹, (MonoidHom.normal_ker _).conj_mem _
    (transvectionUnit_mem_ker_map_quotientMk _ ht) e⟩, fun x ↦
    hs.map_ofGL_conj_transvectionUnit_mul (transvectionUnit_mem_elementarySubgroup _ _) _ _ x rfl,
    ((h : GL (Fin 2) A) 0 0 - 1) * v, ?_⟩
  have hent : ((⟨e * k * e⁻¹, (MonoidHom.normal_ker _).conj_mem _
      (transvectionUnit_mem_ker_map_quotientMk _ ht) e⟩ * h : (GeneralLinearGroup.map (n := Fin 2)
        (Ideal.Quotient.mk I)).ker) : GL (Fin 2) A) 0 0 = (h : GL (Fin 2) A) 0 0 -
      ((h : GL (Fin 2) A) 0 0 - 1) * w *
        ((h : GL (Fin 2) A) 1 0 + z * (h : GL (Fin 2) A) 0 0) := by
    simp only [Subgroup.coe_mul, e, k, transvectionUnit_inv, mul_assoc, Units.val_mul,
      coe_transvectionUnit, Matrix.transvection_mul_apply_same,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ (zero_ne_one : (0 : Fin 2) ≠ 1)]
    ring
  rw [hent]
  linear_combination -((h : GL (Fin 2) A) 0 0 - 1) * hwv

/-! ### Multiplicativity -/

/-- For pairs `(p, a' q)`, `(a', b)` and `(a', c')` such that `p = a a' + b c'`, and `p` and `a'`
are congruent to `1` modulo `q ∈ I`, reciprocity gives
`[a' q/p] = [p q/a'] = [b c' q/a'] = [b/a'] [c'/a']`. -/
private theorem map_eq_mul_of_fst_eq_add (hs : IsMennickeSymbol s) {r p₁ p₂ : MennickePair I}
    {a q : A} (hq : q ∈ I) (h : p₁.fst = p₂.fst) (hfst : r.fst = a * p₁.fst + p₁.snd * p₂.snd)
    (hsnd : r.snd = p₁.fst * q) (hqr : q ∣ r.fst - 1) (hq₁ : q ∣ p₁.fst - 1) :
    s r = s p₁ * s p₂ := by
  have hcop : IsCoprime p₁.fst q := by
    obtain ⟨k, hk⟩ := hq₁
    exact ⟨1, -k, by linear_combination hk⟩
  let r' : MennickePair I := ⟨p₁.fst, r.fst * q, p₁.fst_sub_one_mem, I.mul_mem_left _ hq,
    (hsnd ▸ r.isCoprime).of_mul_right_left.symm.mul_right hcop⟩
  let t : MennickePair I := ⟨p₁.fst, p₁.snd * p₂.snd * q, p₁.fst_sub_one_mem, I.mul_mem_left _ hq,
    (p₁.isCoprime.mul_right (h ▸ p₂.isCoprime)).mul_right hcop⟩
  rw [hs.reciprocity (p' := r') hqr hq₁ hsnd rfl,
    hs.map_eq_of_snd_eq (p := t) (q := r') (t := a * q) rfl (I.mul_mem_left _ hq) (by
      simp only [r', t, hfst]; ring), ← hs.map_mulSnd p₁ p₂ h]
  exact hs.map_eq_of_snd_eq_mul_of_dvd hq (by simpa using hq₁) (by simp [t]) (by simp [t])

/-- **The product formula under coprimality**, for the first row `(a, b)` of a matrix `g` and a
matrix `g' = [[a', b'], [c', d']]`: if `a'` and the first entry `p = a a' + b c'` of the first
row `(p, r)` of `g g'` are congruent to `1` modulo some `q ∈ I`, and `a'` is coprime to `b`, then
`[r/p] = [b/a] [b'/a']`. -/
private theorem map_eq_mul_of_isCoprime [IsDedekindDomain A] (hs : IsMennickeSymbol s)
    {P G G' : MennickePair I} {c' d' q : A} (hc' : c' ∈ I)
    (hdet : IsUnit (G'.fst * d' - G'.snd * c')) (hP₀ : P.fst = G.fst * G'.fst + G.snd * c')
    (hP₁ : P.snd = G.fst * G'.snd + G.snd * d') (hq : q ∈ I) (hq' : q ∣ G'.fst - 1)
    (hqP : q ∣ P.fst - 1) (hcop : IsCoprime G.snd G'.fst) : s P = s G * s G' := by
  obtain ⟨u, hu⟩ := hdet
  have hac : IsCoprime G'.fst c' :=
    ⟨d' * ↑u⁻¹, -(G'.snd * ↑u⁻¹), by linear_combination -(↑u⁻¹ : A) * hu + u.inv_mul⟩
  have hPq : IsCoprime P.fst q := by
    obtain ⟨k, hk⟩ := hqP
    exact ⟨1, -k, by linear_combination hk⟩
  have hPb : IsCoprime P.fst G.snd := hP₀ ▸ (G.isCoprime.mul_left hcop.symm).add_mul_left_left c'
  have hPa : IsCoprime P.fst G'.fst := by
    rw [hP₀, add_comm]
    exact (hcop.mul_left hac.symm).add_mul_right_left G.fst
  -- The pairs `(p, b)`, `(p, a' q)`, `(a a', b)`, `(a', b)` and `(a', c')`.
  let Pb : MennickePair I := ⟨P.fst, G.snd, P.fst_sub_one_mem, G.snd_mem, hPb⟩
  let Pa : MennickePair I := ⟨P.fst, G'.fst * q, P.fst_sub_one_mem, I.mul_mem_left _ hq,
    hPa.mul_right hPq⟩
  let Gb : MennickePair I := ⟨G.fst * G'.fst, G.snd,
    by simpa [mul_sub, sub_add_sub_cancel] using
      I.add_mem (I.mul_mem_left G.fst G'.fst_sub_one_mem) G.fst_sub_one_mem,
    G.snd_mem, G.isCoprime.mul_left hcop.symm⟩
  let G'b : MennickePair I := ⟨G'.fst, G.snd, G'.fst_sub_one_mem, G.snd_mem, hcop.symm⟩
  let G'c : MennickePair I := ⟨G'.fst, c', G'.fst_sub_one_mem, hc', hac⟩
  -- `[r/p] [a' q/p] = [b/p]`, since `r a' q = b (q u) + (b' q) p` and `p ≡ 1` modulo `q u`.
  have h₁ : s P * s Pa = s Pb := by
    let R : MennickePair I := ⟨P.fst, G.snd * (q * u), P.fst_sub_one_mem,
      I.mul_mem_right _ G.snd_mem, hPb.mul_right
        ((isCoprime_mul_unit_right_right u.isUnit _ _).2 hPq)⟩
    rw [← hs.map_mulSnd P Pa rfl,
      hs.map_eq_of_snd_eq (p := R) (q := P.mulSnd Pa rfl) (t := G'.snd * q)
        (by simp [R]) (I.mul_mem_left _ hq) (by
          simp only [MennickePair.mulSnd_snd, Pa, R, hP₁, hP₀, hu]; ring)]
    exact hs.map_eq_of_snd_eq_mul_of_dvd (p := Pb) (I.mul_mem_right _ hq)
      ((Units.mul_right_dvd).2 hqP) rfl rfl
  -- `[b/p] = [b/(a a')] = [b/a] [b/a']`.
  have h₂ : s Pb = s G * s G'b :=
    (hs.map_eq_of_fst_eq (p := Gb) (q := Pb) c' (by simp only [Pb, Gb, hP₀]; ring) rfl).trans
      (hs.map_eq_mul_of_fst_eq_mul (p₁ := G) (p₂ := G'b) (q := Gb) rfl rfl rfl)
  -- `[a' q/p] = [b/a'] [c'/a']`, by reciprocity.
  have h₃ : s Pa = s G'b * s G'c :=
    hs.map_eq_mul_of_fst_eq_add (a := G.fst) hq rfl hP₀ rfl hqP hq'
  have h₄ : s G' * s G'c = 1 := hs.map_mul_map_eq_one rfl (d := d') (hu ▸ u.isUnit)
  have h₅ : Commute (s G'b) (s G') := hs.commute_of_fst_eq rfl
  -- Cancel `[b/a']`, using that symbols with the denominator `a'` commute.
  rw [h₂, h₃, eq_inv_of_mul_eq_one_right h₄, ← eq_mul_inv_iff_mul_eq] at h₁
  rw [h₁, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (s G'b), h₅.eq, mul_inv_cancel_right]

/-- The product formula for `g g'` when the upper-left entry of `g'` is nonzero. -/
private theorem map_ofGL_mul_of_ne_zero [IsDedekindDomain A] (hs : IsMennickeSymbol s)
    (g g' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hg' : (g' : GL (Fin 2) A) 0 0 ≠ 0) : s (ofGL (g * g')) = s (ofGL g) * s (ofGL g') := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · have H (p : MennickePair (⊥ : Ideal A)) : s p = 1 := by
      rw [← _root_.map_one (MennickeGroup.lift ⟨s, hs⟩), ← Subsingleton.elim (MennickeGroup.of p) 1,
        MennickeGroup.lift_of]
    simp [H]
  have ha' : (g' : GL (Fin 2) A) 0 0 - 1 ∈ I := by simpa using (ofGL g').fst_sub_one_mem
  obtain ⟨q, hqI, hq₀, hq'⟩ : ∃ q ∈ I, q ≠ 0 ∧ q ∣ (g' : GL (Fin 2) A) 0 0 - 1 := by
    by_cases h : (g' : GL (Fin 2) A) 0 0 - 1 = 0
    · obtain ⟨q, hqI, hq₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      exact ⟨q, hqI, hq₀, h ▸ dvd_zero q⟩
    · exact ⟨_, ha', h, dvd_rfl⟩
  -- First make the upper-left entry of `g g'` congruent to `1` modulo `q`.
  obtain ⟨y, hy, hyq⟩ := hs.exists_mul_apply_zero_zero_modEq_one hq₀ (g * g')
  -- Then make the upper-right entry of `y g` coprime to the upper-left entry of `g'`, adding to
  -- the first row of `y g` a multiple of `q` times the second one; this is possible as `q` is a
  -- unit modulo `a'`.
  obtain ⟨t, ht⟩ := (GeneralLinearGroup.isCoprime_col ((y * g : _) : GL (Fin 2) A)
    1).exists_isCoprime_add_mul hg'
  obtain ⟨e, he⟩ := hq'
  have hcI : q * -(e * t) ∈ I := I.mul_mem_right _ hqI
  let k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨transvectionUnit zero_ne_one (q * -(e * t)), transvectionUnit_mem_ker_map_quotientMk _ hcI⟩
  have hk (x : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
      s (ofGL (k * x)) = s (ofGL x) :=
    hs.map_ofGL_conj_transvectionUnit_mul (c := q * -(e * t)) (one_mem _) zero_ne_one k x
      (by simp [k])
  have hk₀ (x : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) (j : Fin 2) :
      ((k * x : _) : GL (Fin 2) A) 0 j =
        (x : GL (Fin 2) A) 0 j + q * -(e * t) * (x : GL (Fin 2) A) 1 j := by
    rw [Subgroup.coe_mul, Units.val_mul, coe_transvectionUnit, Matrix.transvection_mul_apply_same]
  have key := hs.map_eq_mul_of_isCoprime (P := ofGL (k * (y * g) * g')) (G := ofGL (k * (y * g)))
    (G' := ofGL g') (c' := (g' : GL (Fin 2) A) 1 0) (d' := (g' : GL (Fin 2) A) 1 1) (q := q)
    (by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g'.property 1 0)
    (by simpa using GeneralLinearGroup.isUnit_mul_sub_mul (g' : GL (Fin 2) A))
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply]) hqI
    (by rw [ofGL_fst, he]; exact dvd_mul_right _ _)
    (by
      rw [ofGL_fst, mul_assoc, hk₀, add_sub_right_comm, mul_assoc y g g', mul_assoc q]
      exact dvd_add hyq (dvd_mul_right _ _))
    (by
      rw [ofGL_snd, ofGL_fst, hk₀]
      convert ht.add_mul_right_left (-(t * ((y * g : _) : GL (Fin 2) A) 1 1)) using 1
      linear_combination (t * ((y * g : _) : GL (Fin 2) A) 1 1) * he)
  rwa [mul_assoc k, hk, hk, mul_assoc y, hy, hy] at key

/-- **The value of a Mennicke symbol on first rows is multiplicative** (Kubota;
Bass–Milnor–Serre, Theorem 6.1): over a Dedekind domain, the symbol of the first row of a product
`g g'` in `GL₂(A, I)` is the product of the symbols of the first rows of `g` and `g'`. -/
theorem map_ofGL_mul [IsDedekindDomain A] (hs : IsMennickeSymbol s)
    (g g' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (g * g')) = s (ofGL g) * s (ofGL g') := by
  by_cases hg' : (g' : GL (Fin 2) A) 0 0 = 0
  · -- Here `b'` is a unit of `I`, so `I = A`; replace `g'` by `g' e₁₀(1)`.
    have hI : (1 : A) ∈ I := by
      simpa [hg'] using I.neg_mem (ofGL g').fst_sub_one_mem
    have hb' : (g' : GL (Fin 2) A) 0 1 ≠ 0 := fun h ↦ by
      have := GeneralLinearGroup.isCoprime_row (g' : GL (Fin 2) A) 0
      rw [hg', h, isCoprime_zero_left] at this
      exact not_isUnit_zero this
    let k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
      ⟨transvectionUnit one_ne_zero 1, transvectionUnit_mem_ker_map_quotientMk _ hI⟩
    have key := hs.map_ofGL_mul_of_ne_zero g (g' * k) (by
      rw [Subgroup.coe_mul, coe_mul_transvectionUnit_apply]
      simpa [hg'] using hb')
    rwa [← mul_assoc, hs.map_ofGL_mul_transvectionUnit _ k one_ne_zero rfl,
      hs.map_ofGL_mul_transvectionUnit _ k one_ne_zero rfl] at key
  · exact hs.map_ofGL_mul_of_ne_zero g g' hg'

/-! ### Kubota's homomorphism -/

section Kubota

variable [IsDedekindDomain A] (hs : IsMennickeSymbol s)

/-- **Kubota's homomorphism** `GL₂(A, I) →* C` of a Mennicke symbol over a Dedekind domain, sending
`[[a, b], [c, d]]` to `[b/a]`. -/
def kubotaGL : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C where
  toFun g := s (ofGL g)
  map_one' := by rw [ofGL_one, hs.map_one]
  map_mul' := hs.map_ofGL_mul

@[simp low]
theorem kubotaGL_apply (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGL g = s (ofGL g) :=
  (rfl)

/-- **Kubota's homomorphism** `SL₂(A, I) →* C` of a Mennicke symbol over a Dedekind domain, sending
`[[a, b], [c, d]]` to `[b/a]`: the restriction of `Ideal.IsMennickeSymbol.kubotaGL`. -/
def kubotaSL : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C :=
  hs.kubotaGL.comp (SpecialLinearGroup.kerMapToGL _)

@[simp low]
theorem kubotaSL_apply (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaSL g = s (ofSL g) := by
  rw [kubotaSL, MonoidHom.comp_apply, kubotaGL_apply, ofGL_kerMapToGL]

/-- The restriction of Kubota's homomorphism on `GL₂(A, I)` to `SL₂(A, I)`. -/
@[simp]
theorem kubotaGL_comp_kerMapToGL :
    hs.kubotaGL.comp (SpecialLinearGroup.kerMapToGL _) = hs.kubotaSL :=
  (rfl)

/-- Transposition inverts Kubota's homomorphism: `κ gᵀ = (κ g)⁻¹`. In particular the kernel is
stable under transposition. -/
@[simp]
theorem kubotaGL_unop_transpose
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGL (GeneralLinearGroup.transposeMulEquivKerMap (Fin 2) (Ideal.Quotient.mk I) g).unop =
      (hs.kubotaGL g)⁻¹ :=
  hs.map_ofGL_eq_inv_of_transpose (by simp)

/-- Kubota's homomorphism kills the lower triangular matrices of `GL₂(A, I)`, and in particular the
diagonal ones. -/
theorem kubotaGL_eq_one_of_apply_zero_one
    {g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hg : (g : GL (Fin 2) A) 0 1 = 0) : hs.kubotaGL g = 1 :=
  hs.map_eq_one_of_snd_eq_zero (by rw [ofGL_snd, hg])

/-- Kubota's homomorphism kills the upper triangular matrices of `GL₂(A, I)`. -/
theorem kubotaGL_eq_one_of_apply_one_zero
    {g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hg : (g : GL (Fin 2) A) 1 0 = 0) : hs.kubotaGL g = 1 := by
  rw [← inv_eq_one, ← hs.kubotaGL_unop_transpose]
  exact hs.kubotaGL_eq_one_of_apply_zero_one (by simp [hg])

/-- Kubota's homomorphism kills the elementary matrices of `GL₂(A, I)`. -/
theorem kubotaGL_eq_one_of_coe_eq_transvectionUnit {i j : Fin 2} (hij : i ≠ j) {c : A}
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hg : (g : GL (Fin 2) A) = transvectionUnit hij c) : hs.kubotaGL g = 1 := by
  rw [← one_mul g, kubotaGL_apply, hs.map_ofGL_mul_transvectionUnit 1 g hij hg, ofGL_one,
    hs.map_one]

/-- Kubota's homomorphism is invariant under conjugation by the elementary matrices of `GL₂(A)`. -/
theorem kubotaGL_conj_of_mem_elementarySubgroup {e : GL (Fin 2) A}
    (he : e ∈ elementarySubgroup (Fin 2) A)
    (x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin 2) A) = e * x * e⁻¹) : hs.kubotaGL x' = hs.kubotaGL x :=
  hs.map_ofGL_conj he x x' hx'

/-- Kubota's homomorphism is invariant under conjugation by the diagonal matrices of `GL₂(A)`. -/
theorem kubotaGL_conj_diagonal (d : Fin 2 → Aˣ)
    (x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin 2) A) =
      GeneralLinearGroup.diagonal d * x * (GeneralLinearGroup.diagonal d)⁻¹) :
    hs.kubotaGL x' = hs.kubotaGL x := by
  refine hs.map_eq_of_snd_eq_mul_of_isUnit (d 0 * (d 1)⁻¹).isUnit ?_ ?_
  · rw [ofGL_fst, hx', diagGL_mul_mul_inv_apply, ofGL_fst, mul_right_comm, Units.mul_inv, one_mul]
  · rw [ofGL_snd, hx', diagGL_mul_mul_inv_apply, ofGL_snd, Units.val_mul]
    ring

/-- Kubota's homomorphism takes equal values on matrices of `GL₂(A, I)` in oriented relation. The
parameter `t` of the relation is an arbitrary element of `A`. -/
theorem kubotaGL_eq_of_orientedRel {t : A}
    (x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : I.OrientedRel 0 t ((x : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)
      ((x' : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)) : hs.kubotaGL x = hs.kubotaGL x' := by
  -- The first rows are `(a, b)` and `(a, t b)` with `a = 1 + t r` and `r ∈ I`.
  obtain ⟨⟨r, hr, hx, hx'⟩, -, hrow, -⟩ := orientedRel_iff.1 h
  refine (hs.map_eq_of_snd_eq_mul_of_one_sub_eq_mul (t := t) (I.neg_mem hr) ?_ ?_ ?_).symm
  · rw [ofGL_fst, hx]
    ring
  · rw [ofGL_fst, ofGL_fst, hx, hx']
  · rw [ofGL_snd, ofGL_snd, hrow 1 one_ne_zero, mul_comm]

/-! ### Naturality -/

/-- Kubota's homomorphism is natural in the group of values of the symbol. -/
theorem comp_kubotaGL {E : Type*} [Group E] (φ : C →* E) :
    φ.comp hs.kubotaGL = (hs.monoidHom_comp φ).kubotaGL :=
  MonoidHom.ext fun _ ↦ by simp

/-- Kubota's homomorphism on `SL₂(A, I)` is natural in the group of values of the symbol. -/
theorem comp_kubotaSL {E : Type*} [Group E] (φ : C →* E) :
    φ.comp hs.kubotaSL = (hs.monoidHom_comp φ).kubotaSL :=
  MonoidHom.ext fun _ ↦ by simp

/-- **Naturality of Kubota's homomorphism** in the ring and the ideal: for a ring homomorphism
`f : B → A` carrying `J` into `I`, its value at the image under `f` of a matrix of `GL₂(B, J)` is
the value at that matrix of the homomorphism of the symbol restricted along `f`. -/
theorem kubotaGL_eq_of_coe_eq_map {B : Type*} [CommRing B] [IsDedekindDomain B] {J : Ideal B}
    (f : B →+* A) (h : J ≤ I.comap f)
    {x : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)).ker}
    {y : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hxy : (y : GL (Fin 2) A) = GeneralLinearGroup.map f x) :
    hs.kubotaGL y = (hs.comp_map f h).kubotaGL x := by
  rw [kubotaGL_apply, kubotaGL_apply, Function.comp_apply]
  congr 1
  ext <;> simp [hxy]

/-- The restriction of Kubota's homomorphism to a deeper level `J ≤ I` is Kubota's homomorphism of
the restricted symbol. -/
theorem kubotaGL_comp_inclusion {J : Ideal A} (hJI : J ≤ I) :
    hs.kubotaGL.comp (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hJI)) =
      (hs.comp_map (RingHom.id A) (hJI.trans (comap_id I).ge)).kubotaGL :=
  MonoidHom.ext fun x ↦ hs.kubotaGL_eq_of_coe_eq_map _ _ (Units.ext (by ext; simp))

/-- The restriction of Kubota's homomorphism on `SL₂(A, I)` to a deeper level `J ≤ I` is Kubota's
homomorphism of the restricted symbol. -/
theorem kubotaSL_comp_inclusion {J : Ideal A} (hJI : J ≤ I) :
    hs.kubotaSL.comp (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI)) =
      (hs.comp_map (RingHom.id A) (hJI.trans (comap_id I).ge)).kubotaSL :=
  MonoidHom.ext fun x ↦ hs.kubotaGL_eq_of_coe_eq_map _ _ (Units.ext (by ext; simp))

/-! ### The image -/

/-- The image of Kubota's homomorphism on `GL₂(A, I)` is the set of values of the symbol. -/
theorem coe_range_kubotaGL : (hs.kubotaGL.range : Set C) = Set.range s := by
  rw [MonoidHom.coe_range, ← ofGL_surjective.range_comp s]
  exact congrArg Set.range (funext hs.kubotaGL_apply)

/-- The image of Kubota's homomorphism on `SL₂(A, I)` is the set of values of the symbol. -/
theorem coe_range_kubotaSL : (hs.kubotaSL.range : Set C) = Set.range s := by
  rw [MonoidHom.coe_range, ← ofSL_surjective.range_comp s]
  exact congrArg Set.range (funext hs.kubotaSL_apply)

/-- Kubota's homomorphism has the same image on `SL₂(A, I)` as on `GL₂(A, I)`. -/
theorem range_kubotaSL_eq_range_kubotaGL : hs.kubotaSL.range = hs.kubotaGL.range :=
  SetLike.coe_injective (hs.coe_range_kubotaSL.trans hs.coe_range_kubotaGL.symm)

/-- The image of Kubota's homomorphism is the image of the universal Mennicke group. -/
theorem range_lift_eq_range_kubotaSL :
    (MennickeGroup.lift ⟨s, hs⟩).range = hs.kubotaSL.range := by
  refine le_antisymm ?_ ?_
  · rw [MonoidHom.range_eq_map, ← MennickeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le, hs.coe_range_kubotaSL]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, (MennickeGroup.lift_of ⟨s, hs⟩ p).symm⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨MennickeGroup.of (ofSL g), by simp⟩

/-- **The image does not depend on the level** (Bass–Milnor–Serre, Theorem 6.1): the restriction of
Kubota's homomorphism to the principal congruence subgroup of a nonzero level `J ≤ I` has the same
image as on `SL₂(A, I)`. -/
theorem range_kubotaSL_comp_inclusion {J : Ideal A} (hJI : J ≤ I) (hJ : J ≠ ⊥) :
    (hs.kubotaSL.comp
      (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI))).range =
      hs.kubotaSL.range := by
  rw [hs.kubotaSL_comp_inclusion hJI, ← range_lift_eq_range_kubotaSL,
    ← hs.range_lift_eq_range_kubotaSL,
    MonoidHom.range_eq_map (MennickeGroup.lift ⟨s, hs⟩),
    ← MonoidHom.range_eq_top.2 (MennickeGroup.ofLE_surjective hJI hJ), ← MonoidHom.range_comp]
  congr 1
  ext p
  rw [MonoidHom.comp_apply, MennickeGroup.lift_of, MennickeGroup.ofLE_of, MennickeGroup.lift_of]
  exact congrArg s (by ext <;> simp)

/-- **A nontrivial symbol has a noncongruence kernel** (Bass–Milnor–Serre, Theorem 6.1): if the
kernel of Kubota's homomorphism on `SL₂(A, I)` contains the principal congruence subgroup of some
nonzero level `J`, then the symbol is trivial. -/
theorem eq_one_of_ker_map_le_map_ker_kubotaSL {J : Ideal A} (hJ : J ≠ ⊥)
    (h : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)).ker ≤
      hs.kubotaSL.ker.map (Subgroup.subtype _)) : s = 1 := by
  have hJI : J ≤ I := fun t ht ↦ by
    obtain ⟨g, -, hg⟩ := h (SpecialLinearGroup.transvectionKer (zero_ne_one : (0 : Fin 2) ≠ 1)
      ht).property
    have := (ofSL g).snd_mem
    rw [ofSL_snd, ← Subgroup.subtype_apply, hg] at this
    simpa [SpecialLinearGroup.transvection_coe] using this
  funext p
  have hp : s p ∈ hs.kubotaSL.range := by
    rw [← SetLike.mem_coe, hs.coe_range_kubotaSL]
    exact ⟨p, rfl⟩
  rw [← hs.range_kubotaSL_comp_inclusion hJI hJ] at hp
  obtain ⟨g, hg⟩ := hp
  obtain ⟨g', hg', hgg'⟩ := h g.property
  have hinc : Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI) g = g' :=
    Subtype.ext hgg'.symm
  rw [← hg, Pi.one_apply, MonoidHom.comp_apply, hinc, MonoidHom.mem_ker.1 hg']

end Kubota

end IsMennickeSymbol

/-- **`SL₂(A, I)` maps onto the universal Mennicke group** of a Dedekind domain, by Kubota's
homomorphism `[[a, b], [c, d]] ↦ [b/a]` of the universal symbol. -/
theorem MennickeGroup.kubotaSL_surjective [IsDedekindDomain A] :
    Function.Surjective (MennickeGroup.isMennickeSymbol_of (I := I)).kubotaSL := by
  rw [← MonoidHom.range_eq_top, ← IsMennickeSymbol.range_lift_eq_range_kubotaSL,
    MonoidHom.range_eq_top]
  exact fun x ↦ ⟨x, DFunLike.congr_fun (MennickeGroup.hom_ext (ψ := MonoidHom.id _)
    fun p ↦ MennickeGroup.lift_of _ p) x⟩

end Ideal
