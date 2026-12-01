/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Relative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.OrientedRel
public import TauCeti.RingTheory.MennickeSymbol.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Relative
import TauCeti.RingTheory.DedekindDomain.Ideal.SupSpan
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Kubota's homomorphism

Let `A` be a Dedekind domain, `I` an ideal of `A`, and `s : W(A, I) → C` a Mennicke symbol with
values in a group `C`. Sending each matrix `[[a, b], [c, d]]` of the principal congruence
subgroup `GL₂(A, I)` (or `SL₂(A, I)`) to the symbol `[b/a] = s (ofGL g)` defines a group
homomorphism

`Ideal.IsMennickeSymbol.kubotaGL : GL₂(A, I) →* C`

and its restriction `Ideal.IsMennickeSymbol.kubotaSL : SL₂(A, I) →* C` (**Kubota's
homomorphism**, Bass–Milnor–Serre Theorem 6.1).

The proof proceeds in three steps:
1. Over a commutative ring, `s ∘ ofGL` is inverted by transposition
   (`Ideal.IsMennickeSymbol.map_ofGL_eq_inv_of_transpose`) and invariant under conjugation by
   `E₂(A)` and diagonal matrices of `GL₂(A)`, hence under left and right multiplication by the
   relative elementary subgroup `E₂(A, I)`. Over a Dedekind domain, `s (ofGL g)` can also be read
   from the second row (`Ideal.IsMennickeSymbol.map_ofGL_eq_of_row_one`, `[b/a] = [c/d]`), which
   gives invariance under left and right multiplication by level-`I` diagonal matrices.
2. Every matrix `g ∈ GL₂(A, I)` factors up to `diag(det g, 1)` or `diag(1, det g)` into `SL₂(A, I)`,
   reducing multiplicativity on `GL₂(A, I)` to `SL₂(A, I)`.
3. For nonzero nonunit `q ∈ I`, the quotient `A ⧸ qA` is Artinian, hence of Bass stable range at
   most `1`. Lifting elementary reductions from `GL₂(A ⧸ qA)` by Bass Corollary 5.2
   (`TauCeti.exists_mem_relativeElementarySubgroup_map_quotientMk_eq`) moves `M, N ∈ SL₂(A, I)`
   into `SL₂(A, qA)` and arranges `IsCoprime (N 1 0) (M 0 0)`, where multiplicativity reduces to
   Kervaire reciprocity and Lam's identity.

From this we record the remaining assertions of Bass–Milnor–Serre Theorem 6.1: `kubotaGL` kills
`E₂(A, I)` and the congruence part of the diagonal torus (giving `GE₂(A, I) ≤ ker kubotaGL`), is
invariant under `GE₂(A)`-conjugation (giving `[GE₂(A), GL₂(A, I)] ≤ ker kubotaGL`), sends
`Ideal.OrientedRel`-related matrices to the same value, satisfies source naturality under morphisms
of ring–ideal pairs, and (for `0 ≠ J ≤ I`) has the same image on `SL₂(A, J)` as on `SL₂(A, I)`,
yielding the congruence obstruction for nontrivial symbols.

## Main definitions

* `Ideal.IsMennickeSymbol.kubotaGL`: Kubota's homomorphism `GL₂(A, I) →* C` induced by a Mennicke
  symbol `s : W(A, I) → C`.
* `Ideal.IsMennickeSymbol.kubotaSL`: Kubota's homomorphism `SL₂(A, I) →* C`.
* `Ideal.MennickeGroup.kubotaGL`, `Ideal.MennickeGroup.kubotaSL`: the universal Kubota
  homomorphisms `GL₂(A, I) →* C_I` and `SL₂(A, I) →* C_I`.

## Main results

* `Ideal.IsMennickeSymbol.kubotaGL_apply`, `Ideal.IsMennickeSymbol.kubotaSL_apply`,
  `Ideal.IsMennickeSymbol.kubotaGL_kerMapToGL`: evaluation via `ofGL`, `ofSL`, and `kerMapToGL`.
* `Ideal.IsMennickeSymbol.kubotaGL_of_row_one`, `Ideal.IsMennickeSymbol.kubotaSL_of_row_one`:
  evaluation via `ofGLRowOne` and `ofSLRowOne` (the second row `[c/d]`).
* `Ideal.IsMennickeSymbol.kubotaGL_eq_inv_of_transpose`,
  `Ideal.IsMennickeSymbol.kubotaSL_eq_inv_of_transpose`: transposition inverts Kubota's
  homomorphism.
* `Ideal.IsMennickeSymbol.kubotaGL_eq_one_of_mem_relativeElementarySubgroup`,
  `Ideal.IsMennickeSymbol.kubotaGL_diagonalTorus_eq_one`,
  `Ideal.IsMennickeSymbol.relativeElementarySubgroup_sup_diagonalTorus_le_ker_kubotaGL`:
  `GE₂(A, I)` lies in the kernel of `kubotaGL`.
* `Ideal.IsMennickeSymbol.kubotaGL_conj_ge`,
  `Ideal.IsMennickeSymbol.commutator_elementarySubgroup_sup_diagonalTorus_le_ker_kubotaGL`:
  invariance under conjugation by `GE₂(A)`, so `[GE₂(A), GL₂(A, I)] ≤ ker kubotaGL`.
* `Ideal.IsMennickeSymbol.kubotaGL_eq_of_orientedRel`: matrices in oriented relation have the same
  Kubota value.
* `Ideal.IsMennickeSymbol.kubotaGL_comp_mapKer`, `Ideal.IsMennickeSymbol.kubotaSL_comp_mapKer`,
  `Ideal.MennickeGroup.kubotaGL_comp_mapKer`, `Ideal.MennickeGroup.kubotaSL_comp_mapKer`:
  source naturality under morphisms of ring–ideal pairs, ideal inclusions, and ring isomorphisms.
* `Ideal.IsMennickeSymbol.range_kubotaSL_comp_inclusion`,
  `Ideal.IsMennickeSymbol.exists_kubotaSL_ne_one_of_ne_bot`: for `0 ≠ J ≤ I`, `kubotaSL` has the
  same image on `SL₂(A, J)` as on `SL₂(A, I)`, and does not vanish on `SL₂(A, J)` when `s ≠ 1`.

## References

* T. Kubota, *Ein arithmetischer Satz über eine Matrizengruppe*, J. Reine Angew. Math. 222
  (1966), 55–57.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §6, Theorem 6.1
  (including the final assertion on deeper levels `SL₂(A, J)`), and Lemma 8.7(b), condition
  (8.4)₂.
-/

public section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open TauCeti

namespace Ideal

namespace IsMennickeSymbol

open MennickePair

variable {A : Type*} [CommRing A] {I : Ideal A} {C : Type*} [Group C] {s : MennickePair I → C}

/-! ### Invariance under elementary and diagonal operations -/

section Invariance

private theorem map_ofGL_transvectionUnit_mul (hs : IsMennickeSymbol s) {i j : Fin 2}
    (hij : i ≠ j) {t : A} (ht : t ∈ I)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (⟨transvectionUnit hij t,
      (transvectionUnit_mem_ker_map_quotientMk_iff I hij t).2 ht⟩ * g)) = s (ofGL g) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · let t₀ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
      ⟨transvectionUnit hij t, (transvectionUnit_mem_ker_map_quotientMk_iff I hij t).2 ht⟩
    have ht₀ : ((GeneralLinearGroup.transposeKer t₀ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
        Matrix.transvection 1 0 t := by
      rw [GeneralLinearGroup.coe_transposeKer]
      simp [t₀, transposeMulEquiv_transvectionUnit, coe_transvectionUnit]
    have htr : ofGL (GeneralLinearGroup.transposeKer (t₀ * g)) =
        (ofGL (GeneralLinearGroup.transposeKer g)).shiftFst t := by
      ext
      · simp only [ofGL_fst, GeneralLinearGroup.transposeKer_mul, Subgroup.coe_mul, Units.val_mul,
          ht₀, Matrix.mul_transvection_apply_same, shiftFst_fst, ofGL_snd]
      · simp only [ofGL_snd, GeneralLinearGroup.transposeKer_mul, Subgroup.coe_mul, Units.val_mul,
          ht₀, shiftFst_snd]
        rw [Matrix.mul_transvection_apply_of_ne]
        exact one_ne_zero
    rw [← inv_inv (s (ofGL (t₀ * g))), ← hs.map_ofGL_transposeKer_eq_inv (t₀ * g), htr,
      hs.map_shiftFst, hs.map_ofGL_transposeKer_eq_inv, inv_inv]
  · refine congrArg s ?_
    ext <;> simp [coe_transvectionUnit]
  · exact (hij rfl).elim

private theorem map_ofGL_conj_transvectionUnit (hs : IsMennickeSymbol s) {i j : Fin 2}
    (hij : i ≠ j) (r : A)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = transvectionUnit hij r * (g : GL (Fin 2) A) *
      (transvectionUnit hij r)⁻¹) :
    s (ofGL h) = s (ofGL g) := by
  have hlower : ∀ (r' : A)
      {g' h' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker},
      (h' : GL (Fin 2) A) = transvectionUnit one_ne_zero r' * (g' : GL (Fin 2) A) *
        (transvectionUnit one_ne_zero r')⁻¹ → s (ofGL h') = s (ofGL g') := by
    intro r' g' h' hgh'
    have heq : ofGL h' = (ofGL g').shiftFst (-r') := by
      ext <;> simp [hgh', coe_transvectionUnit]
    rw [heq, hs.map_shiftFst]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · have htr : (GeneralLinearGroup.transposeKer h : GL (Fin 2) A) =
        transvectionUnit one_ne_zero (-r) * (GeneralLinearGroup.transposeKer g : GL (Fin 2) A) *
          (transvectionUnit one_ne_zero (-r))⁻¹ := by
      have h' := congrArg
        (fun x : GL (Fin 2) A ↦ (GeneralLinearGroup.transposeMulEquiv (Fin 2) x).unop) hgh
      simpa [map_mul, MulOpposite.unop_mul, transvectionUnit_inv,
        transposeMulEquiv_transvectionUnit, mul_assoc] using h'
    have heq := hlower (-r) htr
    rw [hs.map_ofGL_transposeKer_eq_inv, hs.map_ofGL_transposeKer_eq_inv, inv_inj] at heq
    exact heq
  · exact hlower r hgh
  · exact (hij rfl).elim

private theorem map_ofGL_conj_elementarySubgroup (hs : IsMennickeSymbol s) {e : GL (Fin 2) A}
    (he : e ∈ elementarySubgroup (Fin 2) A) :
    ∀ g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (h : GL (Fin 2) A) = e * (g : GL (Fin 2) A) * e⁻¹ → s (ofGL h) = s (ofGL g) := by
  rw [elementarySubgroup_def] at he
  induction he using Subgroup.closure_induction with
  | mem _ hmem =>
    rcases hmem with ⟨i, j, hij, r, rfl⟩
    exact fun _ _ hgh ↦ map_ofGL_conj_transvectionUnit hs hij r hgh
  | one =>
    intro g h hgh
    have : h = g := Subtype.ext (by simpa using hgh)
    rw [this]
  | mul e₁ e₂ _ _ ih₁ ih₂ =>
    intro g h hgh
    have h₁mem : e₂ * (g : GL (Fin 2) A) * e₂⁻¹ ∈
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 g.property]
      simp
    let g₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := ⟨_, h₁mem⟩
    have hh : (h : GL (Fin 2) A) = e₁ * (g₁ : GL (Fin 2) A) * e₁⁻¹ := by
      rw [hgh]
      simp only [g₁]
      group
    exact (ih₁ g₁ h hh).trans (ih₂ g g₁ rfl)
  | inv e _ ih =>
    intro g h hgh
    have hinv : (g : GL (Fin 2) A) = e * (h : GL (Fin 2) A) * e⁻¹ := by
      rw [hgh]
      group
    exact (ih h g hinv).symm

private theorem map_ofGL_of_mem_relativeElementarySubgroup_mul (hs : IsMennickeSymbol s)
    {e : GL (Fin 2) A} (he : e ∈ relativeElementarySubgroup (Fin 2) A I) :
    ∀ g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (h : GL (Fin 2) A) = e * (g : GL (Fin 2) A) → s (ofGL h) = s (ofGL g) := by
  rw [relativeElementarySubgroup_def] at he
  induction he using Subgroup.closure_induction with
  | mem _ hmem =>
    rcases hmem with ⟨u, hu, i, j, hij, a, ha, rfl⟩
    intro g h hgh
    have hconj : u⁻¹ * (g : GL (Fin 2) A) * u ∈
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 g.property]
      simp
    let g₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := ⟨_, hconj⟩
    let t : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
      ⟨transvectionUnit hij a, (transvectionUnit_mem_ker_map_quotientMk_iff I hij a).2 ha⟩
    have hStep : (h : GL (Fin 2) A) = u * ((t * g₁ : _) : GL (Fin 2) A) * u⁻¹ := by
      rw [hgh]
      simp only [t, g₁, Subgroup.coe_mul]
      group
    have hg₁ : (g₁ : GL (Fin 2) A) = u⁻¹ * (g : GL (Fin 2) A) * (u⁻¹)⁻¹ := by
      simp [g₁]
    rw [map_ofGL_conj_elementarySubgroup hs hu (t * g₁) h hStep,
      map_ofGL_transvectionUnit_mul hs hij ha g₁,
      map_ofGL_conj_elementarySubgroup hs (inv_mem hu) g g₁ hg₁]
  | one =>
    intro g h hgh
    have : h = g := Subtype.ext (by simpa using hgh)
    rw [this]
  | mul _ e₂ _ he₂ ih₁ ih₂ =>
    intro g h hgh
    have he₂' : e₂ ∈ relativeElementarySubgroup (Fin 2) A I := by
      rwa [relativeElementarySubgroup_def]
    let g₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
      ⟨e₂ * (g : GL (Fin 2) A),
        mul_mem (relativeElementarySubgroup_le_ker_map_quotientMk he₂') g.property⟩
    exact (ih₁ g₁ h (by simpa [g₁, mul_assoc] using hgh)).trans (ih₂ g g₁ rfl)
  | inv e _ ih =>
    intro g h hgh
    have hg : (g : GL (Fin 2) A) = e * (h : GL (Fin 2) A) := by
      rw [hgh]
      group
    exact (ih h g hg).symm

private theorem map_ofGL_mul_of_mem_relativeElementarySubgroup (hs : IsMennickeSymbol s)
    {e : GL (Fin 2) A} (he : e ∈ relativeElementarySubgroup (Fin 2) A I)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = (g : GL (Fin 2) A) * e) :
    s (ofGL h) = s (ofGL g) := by
  have htr : (GeneralLinearGroup.transposeKer h : GL (Fin 2) A) =
      (GeneralLinearGroup.transposeMulEquiv (Fin 2) e).unop *
        (GeneralLinearGroup.transposeKer g : GL (Fin 2) A) := by
    simp [hgh]
  rw [← inv_inv (s (ofGL h)), ← inv_inv (s (ofGL g)), ← hs.map_ofGL_transposeKer_eq_inv h,
    ← hs.map_ofGL_transposeKer_eq_inv g,
    map_ofGL_of_mem_relativeElementarySubgroup_mul hs
      (transposeMulEquiv_mem_relativeElementarySubgroup he)
      (GeneralLinearGroup.transposeKer g) (GeneralLinearGroup.transposeKer h) htr]

end Invariance

/-! ### Multiplicativity on `SL₂(A, I)` and `GL₂(A, I)` -/

section Multiplicativity

/-- Conditional multiplicativity step on `SL₂(A, qA)` when `(N 1 0)` and `(M 0 0)` are coprime:
the reciprocity step relating `[B₀ / A₀] [c / A₀]` to `[b' / a'] [c / a']`. -/
private theorem map_ofGL_mul_coprime_step (hs : IsMennickeSymbol s) {q : A} (hq : q ∈ I)
    (M N : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker)
    (hdetN : GeneralLinearGroup.det (N : GL (Fin 2) A) = 1)
    (hcop : IsCoprime ((N : GL (Fin 2) A) 1 0) ((M : GL (Fin 2) A) 0 0))
    (pc : MennickePair I)
    (hpc₁ : pc.fst = (Subgroup.inclusion
      (GeneralLinearGroup.ker_map_quotientMk_mono (n := Fin 2) ((span_singleton_le_iff_mem I).2 hq))
      (M * N) : GL (Fin 2) A) 0 0)
    (hpc₂ : pc.snd = (N : GL (Fin 2) A) 1 0)
    (q₁ : MennickePair I) (hq₁₁ : q₁.fst = (M : GL (Fin 2) A) 0 0)
    (hq₁₂ : q₁.snd = (N : GL (Fin 2) A) 1 0) :
    let ιq := Subgroup.inclusion
      (GeneralLinearGroup.ker_map_quotientMk_mono (n := Fin 2) ((span_singleton_le_iff_mem I).2 hq))
    s (ofGL (ιq M * ιq N)) * s pc = s (ofGL (ιq M)) * s q₁ := by
  let ιq := Subgroup.inclusion
    (GeneralLinearGroup.ker_map_quotientMk_mono (n := Fin 2) ((span_singleton_le_iff_mem I).2 hq))
  set p := ofGL (ιq M * ιq N)
  set p' := ofGL (ιq M)
  set a' := (M : GL (Fin 2) A) 0 0
  set A₀ := ((ιq M * ιq N : _) : GL (Fin 2) A) 0 0
  have hp₁ : p.fst = A₀ := by simp [p, A₀]
  have hp'₁ : p'.fst = a' := by simp [p', a', ιq]
  have hqa' : q ∣ a' - 1 := mem_span_singleton.1 <| by
    simpa [a'] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 M.property 0 0
  have hqA₀ : q ∣ A₀ - 1 := mem_span_singleton.1 <| by
    have hMN : A₀ = ((M * N : _) : GL (Fin 2) A) 0 0 := by simp [A₀, ιq]
    simpa [hMN] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1
      (M * N).property 0 0
  have hA₀def : A₀ = a' * (N : GL (Fin 2) A) 0 0 + p'.snd * (N : GL (Fin 2) A) 1 0 := by
    simp [A₀, a', p', ιq, Matrix.mul_apply, Fin.sum_univ_two]
  have hdetN' : (N : GL (Fin 2) A) 0 0 * (N : GL (Fin 2) A) 1 1 -
      (N : GL (Fin 2) A) 0 1 * (N : GL (Fin 2) A) 1 0 = 1 := by
    simpa [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using congrArg Units.val hdetN
  have hAB : p.snd * (N : GL (Fin 2) A) 1 0 = A₀ * (N : GL (Fin 2) A) 1 1 - a' := by
    have hp2 : p.snd = a' * (N : GL (Fin 2) A) 0 1 + p'.snd * (N : GL (Fin 2) A) 1 1 := by
      simp [p, a', p', ιq, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hp2]
    linear_combination -a' * hdetN' - (N : GL (Fin 2) A) 1 1 * hA₀def
  have hcop_A₀q : IsCoprime A₀ q := by
    simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd hqA₀
  have hcop_a'q : IsCoprime a' q := by
    simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd hqa'
  have ha'b' : IsCoprime a' p'.snd := by simpa [hp'₁] using p'.isCoprime
  have hcop_A₀a' : IsCoprime A₀ a' := by
    rw [hA₀def, add_comm]; exact (ha'b'.symm.mul_left hcop).add_mul_left_left _
  let rAq : MennickePair I := ⟨A₀, a' * q, hp₁ ▸ p.fst_sub_one_mem, I.mul_mem_left _ hq,
    hcop_A₀a'.mul_right hcop_A₀q⟩
  let rnegAq : MennickePair I := ⟨A₀, -(a' * q), hp₁ ▸ p.fst_sub_one_mem,
    I.neg_mem (I.mul_mem_left _ hq), rAq.isCoprime.neg_right⟩
  let ra'q : MennickePair I := ⟨a', A₀ * q, hp'₁ ▸ p'.fst_sub_one_mem, I.mul_mem_left _ hq,
    hcop_A₀a'.symm.mul_right hcop_a'q⟩
  have hpc₁' : pc.fst = A₀ := by
    simpa only [A₀, ιq, _root_.map_mul] using hpc₁
  have hL := hs.map_mul_pair_of_snd_eq_mul_add hq (p := p) (q₁ := pc) (r := rnegAq)
    (k := -(N : GL (Fin 2) A) 1 1) (by simpa [hp₁] using hqA₀) (hp₁.trans hpc₁'.symm) hp₁.symm
    (by simp only [rnegAq, hpc₂, hp₁]; rw [hAB]; ring)
  have hR := hs.map_mul_pair_of_snd_eq_mul_add hq (p := p') (q₁ := q₁) (r := ra'q)
    (k := (N : GL (Fin 2) A) 0 0) (by simpa [hp'₁] using hqa') (hp'₁.trans hq₁₁.symm) hp'₁.symm
    (by simp only [ra'q, hq₁₂, hA₀def, hp'₁]; ring)
  exact hL.trans ((hs.map_eq_of_snd_eq_neg (p := rAq) (q := rnegAq) rfl rfl).trans
    ((hs.reciprocity (p := rAq) (p' := ra'q) hqA₀ hqa' rfl rfl).trans hR.symm))

/-- Conditional multiplicativity on `SL₂(A, qA)` when `(N 1 0)` and `(M 0 0)` are coprime. -/
private theorem map_ofGL_mul_of_sl_mod (hs : IsMennickeSymbol s) {q : A} (hq : q ∈ I)
    (M N : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker)
    (hdetN : GeneralLinearGroup.det (N : GL (Fin 2) A) = 1)
    (hcop : IsCoprime ((N : GL (Fin 2) A) 1 0) ((M : GL (Fin 2) A) 0 0)) :
    let ιq := Subgroup.inclusion
      (GeneralLinearGroup.ker_map_quotientMk_mono (n := Fin 2) ((span_singleton_le_iff_mem I).2 hq))
    s (ofGL (ιq M * ιq N)) = s (ofGL (ιq M)) * s (ofGL (ιq N)) := by
  let ιq := Subgroup.inclusion
    (GeneralLinearGroup.ker_map_quotientMk_mono (n := Fin 2) ((span_singleton_le_iff_mem I).2 hq))
  set a' := (M : GL (Fin 2) A) 0 0
  set b' := (M : GL (Fin 2) A) 0 1
  set a := (N : GL (Fin 2) A) 0 0
  set c := (N : GL (Fin 2) A) 1 0
  set A₀ := ((ιq M * ιq N : _) : GL (Fin 2) A) 0 0
  have hqa' : q ∣ a' - 1 := mem_span_singleton.1 <| by
    simpa [a'] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 M.property 0 0
  have hqa : q ∣ a - 1 := mem_span_singleton.1 <| by
    simpa [a] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 N.property 0 0
  have hA₀def : A₀ = a' * a + b' * c := by
    simp [A₀, ιq, a', a, b', c, Matrix.mul_apply, Fin.sum_univ_two]
  have hcop_ac : IsCoprime a c := GeneralLinearGroup.isCoprime_col (N : GL (Fin 2) A) 0
  have hcop_A₀c : IsCoprime A₀ c := by
    rw [hA₀def]; exact (hcop.symm.mul_left hcop_ac).add_mul_right_left b'
  have hcI : c ∈ I := (span_singleton_le_iff_mem I).2 hq <| by
    simpa [c] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 N.property 1 0
  let p := ofGL (ιq M * ιq N)
  let p' := ofGL (ιq M)
  have hp₁ : p.fst = A₀ := by simp [p, A₀]
  have hp'₁ : p'.fst = a' := by simp [p', a', ιq]
  have hN₁ : (ofGL (ιq N)).fst = a := by simp [a, ιq]
  let pc : MennickePair I := ⟨A₀, c, hp₁ ▸ p.fst_sub_one_mem, hcI, hcop_A₀c⟩
  let q₁ : MennickePair I := ⟨a', c, hp'₁ ▸ p'.fst_sub_one_mem, hcI, hcop.symm⟩
  let q₂ := ofGL (GeneralLinearGroup.transposeKer (ιq N))
  let ra'ac : MennickePair I := ⟨a' * a, c, by
    rw [← mul_one (1 : A)]
    exact I.mul_sub_mul_mem (hp'₁ ▸ p'.fst_sub_one_mem) (hN₁ ▸ (ofGL (ιq N)).fst_sub_one_mem),
    hcI, hcop.symm.mul_left hcop_ac⟩
  have hstep := map_ofGL_mul_coprime_step hs hq M N hdetN hcop pc
    (by simp [pc, A₀, ιq, _root_.map_mul]) rfl q₁ rfl rfl
  dsimp only at hstep
  have hpc : s pc = s q₂ * s q₁ := by
    rw [← hs.map_eq_of_fst_eq (p := pc) (q := ra'ac) (-b') (by simp [ra'ac, pc, hA₀def]) rfl]
    exact hs.map_eq_mul_of_fst_eq_mul_of_dvd hq
      (by simpa [q₂, ιq] using hqa) hqa' (by simp [q₂, ιq, ra'ac, c]) rfl
      (by dsimp [ra'ac, q₁, q₂, ιq, a]; simp; ring)
  have hq₂ : s q₂ = (s (ofGL (ιq N)))⁻¹ := hs.map_ofGL_transposeKer_eq_inv _
  rw [hpc, ← mul_assoc] at hstep
  dsimp only at hq₂ ⊢
  rw [eq_mul_inv_of_mul_eq (mul_right_cancel hstep), hq₂, inv_inv]

variable [IsDedekindDomain A]

private theorem map_ofGL_diagGL_mul (hs : IsMennickeSymbol s) (u v : Aˣ)
    (hu : (u : A) - 1 ∈ I) (hv : (v : A) - 1 ∈ I)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff I ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ * g)) =
      s (ofGL g) := by
  let d₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨diagGL ![u, 1],
      (diagGL_mem_ker_map_quotientMk_iff I ![u, 1]).2 (Fin.forall_fin_two.2 ⟨hu, by simp⟩)⟩
  let d₂ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨diagGL ![1, v],
      (diagGL_mem_ker_map_quotientMk_iff I ![1, v]).2 (Fin.forall_fin_two.2 ⟨by simp, hv⟩)⟩
  have hsplit : (⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff I ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ :
      (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) = d₂ * d₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d₁, d₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hd₁ : s (ofGL (d₁ * g)) = s (ofGL g) := by
    have hrow : ofGLRowOne (d₁ * g) = ofGLRowOne g := by
      ext <;> simp [d₁, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hs.map_ofGL_eq_ofGLRowOne (d₁ * g), hs.map_ofGL_eq_ofGLRowOne g, hrow]
  have hd₂ : ofGL (d₂ * (d₁ * g)) = ofGL (d₁ * g) := by
    ext <;> simp [d₂, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hsplit, mul_assoc, hd₂, hd₁]

private theorem map_ofGL_mul_diagGL (hs : IsMennickeSymbol s) (u v : Aˣ)
    (hu : (u : A) - 1 ∈ I) (hv : (v : A) - 1 ∈ I)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (g * ⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff I ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩)) =
      s (ofGL g) := by
  rw [← inv_inv (s (ofGL (g * _))), ← hs.map_ofGL_transposeKer_eq_inv,
    GeneralLinearGroup.transposeKer_mul]
  have htr : GeneralLinearGroup.transposeKer ⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff I ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ =
      ⟨diagGL ![u, v],
        (diagGL_mem_ker_map_quotientMk_iff I ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ := by
    apply Subtype.ext
    apply Units.ext
    simp [GeneralLinearGroup.coe_transposeKer, diagGL_coe, Matrix.diagonal_transpose]
  rw [htr, map_ofGL_diagGL_mul hs u v hu hv (GeneralLinearGroup.transposeKer g),
    hs.map_ofGL_transposeKer_eq_inv, inv_inv]

/-- Multiplicativity on `SL₂(A, I)` in the presence of a nonzero nonunit `q ∈ I`, using Bass
Corollary 5.2 (`exists_mem_relativeElementarySubgroup_map_quotientMk_eq`) to lift reductions
modulo `qA`. -/
private theorem map_ofGL_mul_of_sl (hs : IsMennickeSymbol s) {q : A} (hq : q ∈ I) (hq0 : q ≠ 0)
    (hqu : ¬ IsUnit q) (M N : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hdetM : GeneralLinearGroup.det (M : GL (Fin 2) A) = 1)
    (hdetN : GeneralLinearGroup.det (N : GL (Fin 2) A) = 1) :
    s (ofGL (M * N)) = s (ofGL M) * s (ofGL N) := by
  let ιq := Subgroup.inclusion
    (GeneralLinearGroup.ker_map_quotientMk_mono (n := Fin 2) ((span_singleton_le_iff_mem I).2 hq))
  have : IsArtinianRing (A ⧸ span {q}) := isArtinianRing_quotient_span_singleton A hq0
  have hSR : HasStableRangeLE (A ⧸ span {q}) 1 :=
    hasStableRangeLE_one_of_finite_maximalSpectrum _
  obtain ⟨e₁, he₁, he₁map⟩ :=
    exists_mem_relativeElementarySubgroup_map_quotientMk_eq I (span {q}) hSR M hdetM
  obtain ⟨e₂, he₂, he₂map⟩ :=
    exists_mem_relativeElementarySubgroup_map_quotientMk_eq I (span {q}) hSR N hdetN
  let M' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker :=
    ⟨e₁⁻¹ * (M : GL (Fin 2) A), by rw [MonoidHom.mem_ker, map_mul, map_inv, he₁map, inv_mul_cancel]⟩
  let N' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker :=
    ⟨(N : GL (Fin 2) A) * e₂⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he₂map, mul_inv_cancel]⟩
  let MN₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨e₁⁻¹ * ((M * N : _) : GL (Fin 2) A),
      mul_mem (relativeElementarySubgroup_le_ker_map_quotientMk (inv_mem he₁)) (M * N).property⟩
  have hMN : s (ofGL (ιq M' * ιq N')) = s (ofGL (M * N)) :=
    (map_ofGL_mul_of_mem_relativeElementarySubgroup hs (inv_mem he₂)
      (by simp [ιq, M', N', MN₁, mul_assoc])).trans
      (map_ofGL_of_mem_relativeElementarySubgroup_mul hs (inv_mem he₁) (M * N) MN₁ rfl)
  have hM' := map_ofGL_of_mem_relativeElementarySubgroup_mul hs (inv_mem he₁) M (ιq M') rfl
  have hN' : s (ofGL (ιq N')) = s (ofGL N) :=
    map_ofGL_mul_of_mem_relativeElementarySubgroup hs (inv_mem he₂) rfl
  have hqa' : q ∣ (M' : GL (Fin 2) A) 0 0 - 1 := mem_span_singleton.1 <| by
    simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 M'.property 0 0
  have ha'0 : (M' : GL (Fin 2) A) 0 0 ≠ 0 := fun h ↦
    hqu (isUnit_iff_dvd_one.2 <| dvd_neg.1 <| by simpa [h] using hqa')
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_isCoprime_add_mul_of_ne_zero ha'0
    (GeneralLinearGroup.isCoprime_row (N' : GL (Fin 2) A) 1) hqa'
  let t : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker :=
    ⟨transvectionUnit one_ne_zero (x * q), (transvectionUnit_mem_ker_map_quotientMk_iff _ _ _).2
      (Ideal.mul_mem_left _ x (mem_span_singleton_self q))⟩
  have htI : (t : GL (Fin 2) A) ∈ relativeElementarySubgroup (Fin 2) A I :=
    transvectionUnit_mem_relativeElementarySubgroup _ (I.mul_mem_left x hq)
  have hdetN₁ : GeneralLinearGroup.det ((N' * t : _) : GL (Fin 2) A) = 1 := by
    simp [N', hdetN, MonoidHom.mem_ker.1 (relativeElementarySubgroup_le_ker_det he₂),
      MonoidHom.mem_ker.1 (relativeElementarySubgroup_le_ker_det htI)]
  have hcop : IsCoprime (((N' * t : _) : GL (Fin 2) A) 1 0) ((M' : GL (Fin 2) A) 0 0) := by
    convert hx using 1
    simp only [Subgroup.coe_mul, Units.val_mul, t, coe_transvectionUnit,
      Matrix.mul_transvection_apply_same]
    ring
  have hstep := map_ofGL_mul_of_sl_mod hs hq M' (N' * t) hdetN₁ hcop
  have hL : s (ofGL (ιq M' * ιq (N' * t))) = s (ofGL (ιq M' * ιq N')) :=
    map_ofGL_mul_of_mem_relativeElementarySubgroup hs htI (by simp [ιq, mul_assoc])
  have hR : s (ofGL (ιq (N' * t))) = s (ofGL (ιq N')) :=
    map_ofGL_mul_of_mem_relativeElementarySubgroup hs htI (by simp [ιq])
  rw [← hMN, ← hM', ← hN', ← hL, ← hR, hstep]

/-- Multiplicativity on `GL₂(A, I)` in the presence of a nonzero nonunit `q ∈ I`. -/
private theorem map_ofGL_mul_of_exists_nonunit (hs : IsMennickeSymbol s) {q : A} (hq : q ∈ I)
    (hq0 : q ≠ 0) (hqu : ¬ IsUnit q)
    (g' g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (g' * g)) = s (ofGL g') * s (ofGL g) := by
  have hdet_mem (k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
      ((GeneralLinearGroup.det (k : GL (Fin 2) A) : Aˣ) : A) - 1 ∈ I := by
    have hk : GeneralLinearGroup.det (k : GL (Fin 2) A) ∈
        (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)).ker := by
      rw [← GeneralLinearGroup.map_det_ker_map_quotientMk (n := Fin 2) I]
      exact Subgroup.mem_map_of_mem _ k.property
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
      at hk
    simpa [← Ideal.Quotient.eq_zero_iff_mem, sub_eq_zero] using hk
  let u' := GeneralLinearGroup.det (g' : GL (Fin 2) A)
  let u := GeneralLinearGroup.det (g : GL (Fin 2) A)
  let d' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨diagGL ![u', 1], (diagGL_mem_ker_map_quotientMk_iff I ![u', 1]).2
      (Fin.forall_fin_two.2 ⟨hdet_mem g', by simp⟩)⟩
  let d : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨diagGL ![1, u], (diagGL_mem_ker_map_quotientMk_iff I ![1, u]).2
      (Fin.forall_fin_two.2 ⟨by simp, hdet_mem g⟩)⟩
  let M := d'⁻¹ * g'
  let N := g * d⁻¹
  have hdetM : GeneralLinearGroup.det (M : GL (Fin 2) A) = 1 := by
    simp [M, d', u', Fin.prod_univ_two]
  have hdetN : GeneralLinearGroup.det (N : GL (Fin 2) A) = 1 := by
    simp [N, d, u, Fin.prod_univ_two]
  have hg' : s (ofGL g') = s (ofGL M) := by
    have : g' = d' * M := by simp [M]
    conv_lhs => rw [this]
    exact map_ofGL_diagGL_mul hs u' 1 (hdet_mem g') (by simp) M
  have hg : s (ofGL g) = s (ofGL N) := by
    have : g = N * d := by simp [N]
    conv_lhs => rw [this]
    exact map_ofGL_mul_diagGL hs 1 u (by simp) (hdet_mem g) N
  have hgg' : s (ofGL (g' * g)) = s (ofGL (M * N)) := by
    have h1 : g' * g = d' * (M * N * d) := by simp [M, N, mul_assoc]
    rw [h1, map_ofGL_diagGL_mul hs u' 1 (hdet_mem g') (by simp) (M * N * d)]
    exact map_ofGL_mul_diagGL hs 1 u (by simp) (hdet_mem g) (M * N)
  rw [hgg', hg', hg]
  exact map_ofGL_mul_of_sl hs hq hq0 hqu M N hdetM hdetN

/-- **Multiplicativity of `s ∘ ofGL` on `GL₂(A, I)`** over any Dedekind domain `A`. -/
private theorem map_ofGL_mul (hs : IsMennickeSymbol s)
    (g' g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (g' * g)) = s (ofGL g') * s (ofGL g) := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · have hbot (k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (⊥ : Ideal A))).ker) :
        ofGL k = .one := by
      ext
      · simpa [sub_eq_zero] using (ofGL k).fst_sub_one_mem
      · simpa using (ofGL k).snd_mem
    simp [hbot, hs.map_one]
  · by_cases hf : IsField A
    · have hfield (p : MennickePair I) : s p = 1 := by
        by_cases hp : p.fst = 0
        · have hcop := p.isCoprime
          rw [hp, isCoprime_zero_left] at hcop
          exact hs.map_eq_one_of_dvd_snd_sub hcop ⟨0, by simp [hp]⟩
        · let := hf.toField
          exact hs.map_eq_one_of_isUnit_fst (isUnit_iff_ne_zero.2 hp)
      simp [hfield]
    · obtain ⟨m, hm0, hmu⟩ := Ring.exists_not_isUnit_of_not_isField hf
      obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      exact map_ofGL_mul_of_exists_nonunit hs (I.mul_mem_left m hyI) (mul_ne_zero hm0 hy0)
        (fun h ↦ hmu (isUnit_of_mul_isUnit_left h)) g' g

end Multiplicativity

variable [IsDedekindDomain A]

/-! ### Kubota's homomorphisms and Bass–Milnor–Serre Theorem 6.1 -/

/-- **Kubota's homomorphism on `GL₂(A, I)`** (Bass–Milnor–Serre Theorem 6.1): over a Dedekind
domain `A`, sending `[[a, b], [c, d]] ∈ GL₂(A, I)` to `[b/a]` for a Mennicke symbol `s` is a
group homomorphism `GL₂(A, I) →* C`. -/
def kubotaGL (hs : IsMennickeSymbol s) :
    (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C where
  toFun g := s (ofGL g)
  map_one' := by simp [hs.map_one]
  map_mul' := map_ofGL_mul hs

/-- Evaluating `kubotaGL` on `g ∈ GL₂(A, I)` applies `s` to the first-row pair `ofGL g`. -/
@[simp]
theorem kubotaGL_apply (hs : IsMennickeSymbol s)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGL g = s (ofGL g) :=
  (rfl)

/-- **Kubota's homomorphism on `SL₂(A, I)`**: the restriction of `Ideal.IsMennickeSymbol.kubotaGL`
to `SL₂(A, I)`. -/
def kubotaSL (hs : IsMennickeSymbol s) :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C :=
  hs.kubotaGL.comp (SpecialLinearGroup.kerMapToGL _)

/-- Evaluating `kubotaSL` on `g ∈ SL₂(A, I)` applies `s` to the first-row pair `ofSL g`. -/
@[simp]
theorem kubotaSL_apply (hs : IsMennickeSymbol s)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaSL g = s (ofSL g) := by
  rw [kubotaSL, MonoidHom.comp_apply, kubotaGL_apply, ofGL_kerMapToGL]

/-- Evaluating `kubotaGL` on a matrix of `SL₂(A, I)` included via `kerMapToGL` agrees with
`kubotaSL`. -/
theorem kubotaGL_kerMapToGL (hs : IsMennickeSymbol s)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGL (SpecialLinearGroup.kerMapToGL _ g) = hs.kubotaSL g :=
  (rfl)

/-- Evaluating `kubotaSL` on the Bézout completion `p.toSL` recovers `s p`. -/
theorem kubotaSL_toSL (hs : IsMennickeSymbol s) (p : MennickePair I) :
    hs.kubotaSL p.toSL = s p := by
  rw [kubotaSL_apply, ofSL_toSL]

/-- Evaluation of `kubotaGL` from the reversed second row of a matrix:
`kubotaGL [[a, b], [c, d]] = s (ofGLRowOne g) = [c/d]`. -/
theorem kubotaGL_of_row_one (hs : IsMennickeSymbol s)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGL g = s (ofGLRowOne g) :=
  hs.map_ofGL_eq_ofGLRowOne g

/-- Evaluation of `kubotaSL` from the reversed second row of a matrix:
`kubotaSL [[a, b], [c, d]] = s (ofSLRowOne g) = [c/d]`. -/
theorem kubotaSL_of_row_one (hs : IsMennickeSymbol s)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaSL g = s (ofSLRowOne g) := by
  rw [← kubotaGL_kerMapToGL, kubotaGL_of_row_one, ofGLRowOne_kerMapToGL]

/-- Transposition inside `GL₂(A, I)` inverts `kubotaGL`: `kubotaGL gᵀ = (kubotaGL g)⁻¹`. -/
theorem kubotaGL_eq_inv_of_transpose (hs : IsMennickeSymbol s)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGL (GeneralLinearGroup.transposeKer g) = (hs.kubotaGL g)⁻¹ :=
  hs.map_ofGL_transposeKer_eq_inv g

/-- Transposition inside `SL₂(A, I)` inverts `kubotaSL`: `kubotaSL gᵀ = (kubotaSL g)⁻¹`. -/
theorem kubotaSL_eq_inv_of_transpose (hs : IsMennickeSymbol s)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaSL (SpecialLinearGroup.transposeKer g) = (hs.kubotaSL g)⁻¹ := by
  rw [← kubotaGL_kerMapToGL, ← SpecialLinearGroup.kerMapToGL_transposeKer,
    hs.kubotaGL_eq_inv_of_transpose, kubotaGL_kerMapToGL]

/-- **The relative elementary subgroup lies in the kernel of `kubotaGL`**: every element of the
relative elementary subgroup `E₂(A, I)` maps to `1`. -/
theorem kubotaGL_eq_one_of_mem_relativeElementarySubgroup (hs : IsMennickeSymbol s)
    {e : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (he : (e : GL (Fin 2) A) ∈ relativeElementarySubgroup (Fin 2) A I) :
    hs.kubotaGL e = 1 := by
  have h1 : s (ofGL e) = s (ofGL 1) :=
    map_ofGL_of_mem_relativeElementarySubgroup_mul hs he 1 e (by simp)
  simpa [kubotaGL_apply, ofGL_one, hs.map_one] using h1

/-- Every level-`I` elementary matrix maps to `1` under `kubotaGL`. -/
theorem kubotaGL_transvectionUnit_eq_one (hs : IsMennickeSymbol s) {i j : Fin 2} (hij : i ≠ j)
    {t : A} (ht : t ∈ I) :
    hs.kubotaGL ⟨transvectionUnit hij t,
      (transvectionUnit_mem_ker_map_quotientMk_iff I hij t).2 ht⟩ = 1 :=
  hs.kubotaGL_eq_one_of_mem_relativeElementarySubgroup
    (transvectionUnit_mem_relativeElementarySubgroup hij ht)

/-- Every level-`I` diagonal matrix maps to `1` under `kubotaGL`. -/
theorem kubotaGL_diagGL_eq_one (hs : IsMennickeSymbol s) (u v : Aˣ)
    (hu : (u : A) - 1 ∈ I) (hv : (v : A) - 1 ∈ I) :
    hs.kubotaGL ⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff I ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ = 1 := by
  simpa [ofGL_one, hs.map_one] using map_ofGL_diagGL_mul hs u v hu hv 1

/-- Every matrix in the congruence part of the diagonal torus `diagonalTorus A 2 ⊓ GL₂(A, I)`
maps to `1` under `kubotaGL`. -/
theorem kubotaGL_diagonalTorus_eq_one (hs : IsMennickeSymbol s)
    {g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hg : (g : GL (Fin 2) A) ∈ diagonalTorus A 2) :
    hs.kubotaGL g = 1 := by
  obtain ⟨t, ht⟩ := mem_diagonalTorus_iff_exists_diagGL.1 hg
  have hmem : ∀ k, (t k : A) - 1 ∈ I :=
    (diagGL_mem_ker_map_quotientMk_iff I t).1 (ht ▸ g.property)
  have hg_eq : g = ⟨diagGL ![t 0, t 1],
      (diagGL_mem_ker_map_quotientMk_iff I ![t 0, t 1]).2
        (Fin.forall_fin_two.2 ⟨hmem 0, hmem 1⟩)⟩ := by
    apply Subtype.ext
    rw [← ht]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [hg_eq]
  exact hs.kubotaGL_diagGL_eq_one (t 0) (t 1) (hmem 0) (hmem 1)

/-- **Bass–Milnor–Serre Theorem 6.1 (diagonal-elementary kernel inclusion)**: the join of
`E₂(A, I)` and the congruence part of the diagonal torus (`GE₂(A, I)`) lies in `ker kubotaGL`. -/
theorem relativeElementarySubgroup_sup_diagonalTorus_le_ker_kubotaGL
    (hs : IsMennickeSymbol s) :
    (relativeElementarySubgroup (Fin 2) A I).subgroupOf
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ⊔
      (diagonalTorus A 2).subgroupOf
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ≤
      hs.kubotaGL.ker := by
  refine sup_le (fun _ hg ↦ ?_) (fun _ hg ↦ ?_)
  · exact hs.kubotaGL_eq_one_of_mem_relativeElementarySubgroup hg
  · exact hs.kubotaGL_diagonalTorus_eq_one hg

/-- Every level-`I` elementary matrix in `SL₂(A, I)` maps to `1` under `kubotaSL`. -/
theorem kubotaSL_transvection_eq_one (hs : IsMennickeSymbol s) {i j : Fin 2} (hij : i ≠ j)
    {t : A} (ht : t ∈ I) :
    hs.kubotaSL ⟨SpecialLinearGroup.transvection hij t,
      (SpecialLinearGroup.transvection_mem_ker_map_quotientMk_iff I hij t).2 ht⟩ = 1 := by
  rw [← kubotaGL_kerMapToGL]
  have hcoe : SpecialLinearGroup.kerMapToGL (Ideal.Quotient.mk I)
      ⟨SpecialLinearGroup.transvection hij t,
        (SpecialLinearGroup.transvection_mem_ker_map_quotientMk_iff I hij t).2 ht⟩ =
      ⟨transvectionUnit hij t, (transvectionUnit_mem_ker_map_quotientMk_iff I hij t).2 ht⟩ :=
    Subtype.ext ((SpecialLinearGroup.coe_kerMapToGL _ _).trans
      (toGL_transvection_eq_transvectionUnit hij t))
  rw [hcoe]
  exact hs.kubotaGL_transvectionUnit_eq_one hij ht

/-- **`E₂(A)`-conjugation invariance of `kubotaGL`**: conjugating a matrix in `GL₂(A, I)` by an
element of the elementary subgroup `E₂(A)` preserves its Kubota value. -/
theorem kubotaGL_conj_elementarySubgroup (hs : IsMennickeSymbol s) {e : GL (Fin 2) A}
    (he : e ∈ elementarySubgroup (Fin 2) A)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = e * (g : GL (Fin 2) A) * e⁻¹) :
    hs.kubotaGL h = hs.kubotaGL g :=
  map_ofGL_conj_elementarySubgroup hs he g h hgh

/-- **Diagonal-conjugation invariance of `kubotaGL`**: conjugating a matrix in `GL₂(A, I)` by a
diagonal matrix in `GL₂(A)` preserves its Kubota value. -/
theorem kubotaGL_conj_diagGL (hs : IsMennickeSymbol s) (t : Fin 2 → Aˣ)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = diagGL t * (g : GL (Fin 2) A) * (diagGL t)⁻¹) :
    hs.kubotaGL h = hs.kubotaGL g :=
  hs.map_ofGL_conj_diagGL t hgh

/-- **`GE₂(A)`-conjugation invariance of `kubotaGL`**: conjugating a matrix in `GL₂(A, I)` by an
element of `GE₂(A) = E₂(A) ⊔ diagonalTorus A 2` preserves its Kubota value. -/
theorem kubotaGL_conj_ge (hs : IsMennickeSymbol s) {e : GL (Fin 2) A}
    (he : e ∈ elementarySubgroup (Fin 2) A ⊔ diagonalTorus A 2)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = e * (g : GL (Fin 2) A) * e⁻¹) :
    hs.kubotaGL h = hs.kubotaGL g := by
  rw [Subgroup.sup_eq_closure] at he
  induction he using Subgroup.closure_induction generalizing g h with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hs.kubotaGL_conj_elementarySubgroup hx hgh
    · obtain ⟨t, rfl⟩ := mem_diagonalTorus_iff_exists_diagGL.1 hx
      exact hs.kubotaGL_conj_diagGL t hgh
  | one =>
    have : h = g := Subtype.ext (by simpa using hgh)
    rw [this]
  | mul e₁ e₂ _ _ ih₁ ih₂ =>
    have h₁mem : e₂ * (g : GL (Fin 2) A) * e₂⁻¹ ∈
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 g.property]
      simp
    let g₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := ⟨_, h₁mem⟩
    have hh : (h : GL (Fin 2) A) = e₁ * (g₁ : GL (Fin 2) A) * e₁⁻¹ := by
      rw [hgh]
      simp only [g₁]
      group
    exact (ih₁ hh).trans (ih₂ rfl)
  | inv e _ ih =>
    have hinv : (g : GL (Fin 2) A) = e * (h : GL (Fin 2) A) * e⁻¹ := by
      rw [hgh]
      group
    exact (ih hinv).symm

/-- **Bass–Milnor–Serre Theorem 6.1 (commutator kernel inclusion)**:
`[GE₂(A), GL₂(A, I)] ≤ ker kubotaGL`, where `GE₂(A) = E₂(A) ⊔ diagonalTorus A 2`. -/
theorem commutator_elementarySubgroup_sup_diagonalTorus_le_ker_kubotaGL
    (hs : IsMennickeSymbol s) :
    ⁅elementarySubgroup (Fin 2) A ⊔ diagonalTorus A 2,
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker⁆.subgroupOf
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ≤
      hs.kubotaGL.ker := by
  have hle :
      ⁅elementarySubgroup (Fin 2) A ⊔ diagonalTorus A 2,
          (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker⁆ ≤
        hs.kubotaGL.ker.map (Subgroup.subtype _) := by
    rw [Subgroup.commutator_le]
    intro e he g hg
    have hconj : e * g * e⁻¹ ∈
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hg]
      simp
    refine ⟨⟨e * g * e⁻¹, hconj⟩ * ⟨g, hg⟩⁻¹, ?_, by simp [commutatorElement_def, mul_assoc]⟩
    have hconj_eq : hs.kubotaGL ⟨e * g * e⁻¹, hconj⟩ = hs.kubotaGL ⟨g, hg⟩ :=
      hs.kubotaGL_conj_ge he (g := ⟨g, hg⟩) (h := ⟨e * g * e⁻¹, hconj⟩) rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hconj_eq, mul_inv_cancel]
  intro g hg
  obtain ⟨g', hg', hgg'⟩ := hle hg
  rwa [← Subtype.ext hgg']

/-- **Oriented-relation invariance of `kubotaGL`** (Bass–Milnor–Serre Lemma 8.7(b), condition
`(8.4)₂`): if two matrices of `GL₂(A, I)` are in oriented relation `I.OrientedRel i₀ t g h` with
`t ∈ I`, then they have the same Kubota value. -/
theorem kubotaGL_eq_of_orientedRel (hs : IsMennickeSymbol s) {i₀ : Fin 2} {t : A} (ht : t ∈ I)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : I.OrientedRel i₀ t ((g : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)
      ((h : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)) :
    hs.kubotaGL g = hs.kubotaGL h := by
  rcases (by omega : i₀ = 0 ∨ i₀ = 1) with rfl | rfl
  · obtain ⟨⟨r, -, hg₀, hh₀⟩, -, hrow, -⟩ := orientedRel_iff.1 hgh
    have hfa : (ofGL h).fst = (ofGL g).fst := by simp [hg₀, hh₀]
    have hsb : (ofGL h).snd = (ofGL g).snd * t := by
      simpa [mul_comm] using hrow 1 one_ne_zero
    exact (hs.map_eq_of_snd_eq_mul_of_dvd ht ⟨r, by rw [ofGL_fst, hg₀]; ring⟩ hfa hsb).symm
  · obtain ⟨⟨r, -, hg₀, hh₀⟩, -, hrow, -⟩ := orientedRel_iff.1 hgh
    have hqd : (ofGLRowOne h).fst = (ofGLRowOne g).fst := by simp [hg₀, hh₀]
    have hqc : (ofGLRowOne h).snd = (ofGLRowOne g).snd * t := by
      simpa [mul_comm] using hrow 0 zero_ne_one
    rw [hs.kubotaGL_of_row_one g, hs.kubotaGL_of_row_one h]
    exact (hs.map_eq_of_snd_eq_mul_of_dvd ht ⟨r, by simp [hg₀]⟩ hqd hqc).symm

/-- Naturality of `kubotaGL` under postcomposition with a group homomorphism. -/
theorem kubotaGL_monoidHom_comp {E : Type*} [Group E] (hs : IsMennickeSymbol s) (φ : C →* E) :
    (hs.monoidHom_comp φ).kubotaGL = φ.comp hs.kubotaGL := by
  ext x
  simp [kubotaGL_apply]

/-- Naturality of `kubotaSL` under postcomposition with a group homomorphism. -/
theorem kubotaSL_monoidHom_comp {E : Type*} [Group E] (hs : IsMennickeSymbol s) (φ : C →* E) :
    (hs.monoidHom_comp φ).kubotaSL = φ.comp hs.kubotaSL := by
  ext x
  simp [kubotaSL_apply]

/-- The image of `kubotaSL` is the subgroup generated by the values of `s`. -/
theorem range_kubotaSL_eq_closure (hs : IsMennickeSymbol s) :
    hs.kubotaSL.range = Subgroup.closure (Set.range s) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact Subgroup.subset_closure ⟨ofSL g, (hs.kubotaSL_apply g).symm⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨p.toSL, hs.kubotaSL_toSL p⟩

/-- `kubotaGL` and `kubotaSL` have the same image. -/
theorem range_kubotaGL_eq_range_kubotaSL (hs : IsMennickeSymbol s) :
    hs.kubotaGL.range = hs.kubotaSL.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨(ofGL g).toSL, by simp⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨SpecialLinearGroup.kerMapToGL _ g, by simp⟩

end IsMennickeSymbol

namespace IsMennickeSymbol

open MennickePair

/-- Source naturality of `kubotaGL`: precomposing a symbol at level `J` with a morphism
`f : A →+* B` carrying `I` into `J` corresponds to pulling `kubotaGL` back along
`Matrix.GeneralLinearGroup.mapKer f hIJ`. -/
theorem kubotaGL_comp_mapKer {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A]
    [IsDedekindDomain B] {I : Ideal A} {J : Ideal B} {C : Type*} [Group C]
    {s : MennickePair J → C} (hs : IsMennickeSymbol s) (f : A →+* B) (hIJ : I ≤ J.comap f) :
    (hs.comp_map f hIJ).kubotaGL = hs.kubotaGL.comp (GeneralLinearGroup.mapKer f hIJ) := by
  ext g
  simp [kubotaGL_apply]

/-- Source naturality of `kubotaSL`: precomposing a symbol at level `J` with a morphism
`f : A →+* B` carrying `I` into `J` corresponds to pulling `kubotaSL` back along
`Matrix.SpecialLinearGroup.mapKer f hIJ`. -/
theorem kubotaSL_comp_mapKer {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A]
    [IsDedekindDomain B] {I : Ideal A} {J : Ideal B} {C : Type*} [Group C]
    {s : MennickePair J → C} (hs : IsMennickeSymbol s) (f : A →+* B) (hIJ : I ≤ J.comap f) :
    (hs.comp_map f hIJ).kubotaSL = hs.kubotaSL.comp (SpecialLinearGroup.mapKer f hIJ) := by
  ext g
  simp [kubotaSL_apply]

/-- Restricting `kubotaGL` along an ideal inclusion `J ≤ I` agrees with `kubotaGL` for the
pulled-back Mennicke symbol on `W(A, J)`. -/
theorem kubotaGL_comp_inclusion {A : Type*} [CommRing A] [IsDedekindDomain A] {I J : Ideal A}
    {C : Type*} [Group C] {s : MennickePair I → C} (hs : IsMennickeSymbol s) (hJI : J ≤ I) :
    (hs.comp_map (RingHom.id A) (hJI.trans (Ideal.comap_id I).ge)).kubotaGL =
      hs.kubotaGL.comp (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hJI)) := by
  ext g
  simp only [MonoidHom.comp_apply, kubotaGL_apply]
  exact congrArg s (by ext <;> simp)

/-- Restricting `kubotaSL` along an ideal inclusion `J ≤ I` agrees with `kubotaSL` for the
pulled-back Mennicke symbol on `W(A, J)`. -/
theorem kubotaSL_comp_inclusion {A : Type*} [CommRing A] [IsDedekindDomain A] {I J : Ideal A}
    {C : Type*} [Group C] {s : MennickePair I → C} (hs : IsMennickeSymbol s) (hJI : J ≤ I) :
    (hs.comp_map (RingHom.id A) (hJI.trans (Ideal.comap_id I).ge)).kubotaSL =
      hs.kubotaSL.comp (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI)) := by
  ext g
  simp only [MonoidHom.comp_apply, kubotaSL_apply]
  exact congrArg s (by ext <;> simp)

end IsMennickeSymbol

namespace MennickeGroup

open MennickePair

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {I : Ideal A}

/-- The universal Kubota homomorphism `GL₂(A, I) →* C_I`. -/
def kubotaGL :
    (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* MennickeGroup I :=
  isMennickeSymbol_of.kubotaGL

/-- The universal Kubota homomorphism `SL₂(A, I) →* C_I`. -/
def kubotaSL :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* MennickeGroup I :=
  isMennickeSymbol_of.kubotaSL

/-- Evaluating the universal `kubotaGL` on `g ∈ GL₂(A, I)` yields the generator `of (ofGL g)`. -/
@[simp]
theorem kubotaGL_apply (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    kubotaGL g = of (ofGL g) :=
  isMennickeSymbol_of.kubotaGL_apply g

/-- Evaluating the universal `kubotaSL` on `g ∈ SL₂(A, I)` yields the generator `of (ofSL g)`. -/
@[simp]
theorem kubotaSL_apply (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    kubotaSL g = of (ofSL g) :=
  isMennickeSymbol_of.kubotaSL_apply g

/-- Factoring `kubotaGL` through the universal Mennicke group. -/
theorem lift_comp_kubotaGL {C : Type*} [Group C] {s : MennickePair I → C}
    (hs : IsMennickeSymbol s) :
    (lift ⟨s, hs⟩).comp (kubotaGL (I := I)) = hs.kubotaGL := by
  ext g
  simp

/-- Factoring `kubotaSL` through the universal Mennicke group. -/
theorem lift_comp_kubotaSL {C : Type*} [Group C] {s : MennickePair I → C}
    (hs : IsMennickeSymbol s) :
    (lift ⟨s, hs⟩).comp (kubotaSL (I := I)) = hs.kubotaSL := by
  ext g
  simp

/-- **Surjectivity of the universal Kubota homomorphism on `SL₂(A, I)`.** -/
theorem kubotaSL_surjective : Function.Surjective (kubotaSL (I := I)) := by
  rw [← MonoidHom.range_eq_top, kubotaSL, IsMennickeSymbol.range_kubotaSL_eq_closure,
    closure_range_of]

/-- **Surjectivity of the universal Kubota homomorphism on `GL₂(A, I)`.** -/
theorem kubotaGL_surjective : Function.Surjective (kubotaGL (I := I)) := by
  rw [← MonoidHom.range_eq_top, kubotaGL, IsMennickeSymbol.range_kubotaGL_eq_range_kubotaSL]
  exact MonoidHom.range_eq_top.2 kubotaSL_surjective

/-- Functoriality of the universal `kubotaGL` under a morphism of ring–ideal pairs. -/
theorem kubotaGL_comp_mapKer {B : Type*} [CommRing B] [IsDedekindDomain B] (f : A →+* B)
    {J : Ideal B} (hIJ : I ≤ J.comap f) :
    (kubotaGL (I := J)).comp (GeneralLinearGroup.mapKer f hIJ) =
      (MennickeGroup.map f hIJ).comp (kubotaGL (I := I)) := by
  ext g
  simp [kubotaGL_apply]

/-- Functoriality of the universal `kubotaSL` under a morphism of ring–ideal pairs. -/
theorem kubotaSL_comp_mapKer {B : Type*} [CommRing B] [IsDedekindDomain B] (f : A →+* B)
    {J : Ideal B} (hIJ : I ≤ J.comap f) :
    (kubotaSL (I := J)).comp (SpecialLinearGroup.mapKer f hIJ) =
      (MennickeGroup.map f hIJ).comp (kubotaSL (I := I)) := by
  ext g
  simp [kubotaSL_apply]

/-- Functoriality of the universal `kubotaGL` across a ring isomorphism `e : A ≃+* B`. -/
theorem kubotaGL_comp_mapKer_ringEquiv {B : Type*} [CommRing B] [IsDedekindDomain B]
    (e : A ≃+* B) :
    (kubotaGL (I := I.map (e : A →+* B))).comp
        (GeneralLinearGroup.mapKer (e : A →+* B) Ideal.le_comap_map) =
      (MennickeGroup.map (e : A →+* B) Ideal.le_comap_map).comp (kubotaGL (I := I)) :=
  kubotaGL_comp_mapKer (e : A →+* B) Ideal.le_comap_map

/-- Functoriality of the universal `kubotaSL` across a ring isomorphism `e : A ≃+* B`. -/
theorem kubotaSL_comp_mapKer_ringEquiv {B : Type*} [CommRing B] [IsDedekindDomain B]
    (e : A ≃+* B) :
    (kubotaSL (I := I.map (e : A →+* B))).comp
        (SpecialLinearGroup.mapKer (e : A →+* B) Ideal.le_comap_map) =
      (MennickeGroup.map (e : A →+* B) Ideal.le_comap_map).comp (kubotaSL (I := I)) :=
  kubotaSL_comp_mapKer (e : A →+* B) Ideal.le_comap_map

/-- Restriction of `kubotaGL` from `GL₂(A, I)` to `GL₂(A, J)` for `J ≤ I` factors through the
transition map `C_J →* C_I`. -/
theorem kubotaGL_comp_inclusion {J : Ideal A} (hJI : J ≤ I) :
    (kubotaGL (I := I)).comp
        (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hJI)) =
      (ofLE hJI).comp (kubotaGL (I := J)) := by
  ext g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, kubotaGL_apply, kubotaGL_apply, ofLE_of]
  congr 1
  ext <;> simp

/-- Restriction of `kubotaSL` from `SL₂(A, I)` to `SL₂(A, J)` for `J ≤ I` factors through the
transition map `C_J →* C_I`. -/
theorem kubotaSL_comp_inclusion {J : Ideal A} (hJI : J ≤ I) :
    (kubotaSL (I := I)).comp
        (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI)) =
      (ofLE hJI).comp (kubotaSL (I := J)) := by
  ext g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, kubotaSL_apply, kubotaSL_apply, ofLE_of]
  congr 1
  ext <;> simp

/-- **Bass–Milnor–Serre Theorem 6.1 (final assertion, universal `SL₂` form)**: for every nonzero
ideal `J ≤ I`, the restriction of `MennickeGroup.kubotaSL` to `SL₂(A, J)` is still surjective onto
`C_I`. -/
theorem kubotaSL_comp_inclusion_surjective {J : Ideal A} (hJI : J ≤ I) (hJ : J ≠ ⊥) :
    Function.Surjective ((kubotaSL (I := I)).comp
      (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI))) := by
  rw [kubotaSL_comp_inclusion, MonoidHom.coe_comp]
  exact (ofLE_surjective hJI hJ).comp kubotaSL_surjective

/-- **Bass–Milnor–Serre Theorem 6.1 (final assertion, universal `GL₂` form)**: for every nonzero
ideal `J ≤ I`, the restriction of `MennickeGroup.kubotaGL` to `GL₂(A, J)` is still surjective onto
`C_I`. -/
theorem kubotaGL_comp_inclusion_surjective {J : Ideal A} (hJI : J ≤ I) (hJ : J ≠ ⊥) :
    Function.Surjective ((kubotaGL (I := I)).comp
      (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hJI))) := by
  rw [kubotaGL_comp_inclusion, MonoidHom.coe_comp]
  exact (ofLE_surjective hJI hJ).comp kubotaGL_surjective

end MennickeGroup

namespace IsMennickeSymbol

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {I : Ideal A} {C : Type*} [Group C]
  {s : MennickePair I → C}

/-- **Bass–Milnor–Serre Theorem 6.1 (final assertion, arbitrary symbol)**: for `0 ≠ J ≤ I`,
`kubotaSL` has the same image on `SL₂(A, J)` as on `SL₂(A, I)`. -/
theorem range_kubotaSL_comp_inclusion (hs : IsMennickeSymbol s) {J : Ideal A} (hJI : J ≤ I)
    (hJ : J ≠ ⊥) :
    (hs.kubotaSL.comp
      (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI))).range =
      hs.kubotaSL.range := by
  refine le_antisymm (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', hg'⟩ :=
    MennickeGroup.kubotaSL_comp_inclusion_surjective hJI hJ (MennickeGroup.kubotaSL g)
  refine ⟨g', ?_⟩
  have h := congrArg (MennickeGroup.lift ⟨s, hs⟩) hg'
  simp only [MonoidHom.comp_apply] at h ⊢
  rw [← MonoidHom.comp_apply (MennickeGroup.lift ⟨s, hs⟩) MennickeGroup.kubotaSL,
    MennickeGroup.lift_comp_kubotaSL] at h
  rw [← MonoidHom.comp_apply (MennickeGroup.lift ⟨s, hs⟩) MennickeGroup.kubotaSL,
    MennickeGroup.lift_comp_kubotaSL] at h
  exact h

/-- **Bass–Milnor–Serre Theorem 6.1 (congruence obstruction)**: if `s : W(A, I) → C` is a
nontrivial Mennicke symbol, then for every nonzero ideal `J ≤ I`, `kubotaSL` does not vanish on
`SL₂(A, J)`. -/
theorem exists_kubotaSL_ne_one_of_ne_bot (hs : IsMennickeSymbol s) (hne : ∃ p, s p ≠ 1)
    {J : Ideal A} (hJI : J ≤ I) (hJ : J ≠ ⊥) :
    ∃ g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)).ker,
      hs.kubotaSL (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI) g) ≠ 1 := by
  obtain ⟨p, hp⟩ := hne
  have hmem : s p ∈
      (hs.kubotaSL.comp
        (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI))).range := by
    rw [hs.range_kubotaSL_comp_inclusion hJI hJ]
    exact ⟨p.toSL, hs.kubotaSL_toSL p⟩
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, fun h ↦ hp (hg.symm.trans h)⟩

end IsMennickeSymbol

end Ideal
