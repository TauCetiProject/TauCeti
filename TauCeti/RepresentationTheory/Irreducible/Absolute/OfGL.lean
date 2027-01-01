/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Span
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility of matrix representations

For a matrix representation `ρ : G →* GL(n, k)` over a field,
`Representation.IsAbsolutelyIrreducible` asks, in Burnside's formulation, that the matrices `ρ g`
span `M_n(k)`. This file compares that
condition with irreducibility after extension of scalars, which is how absolute irreducibility of a
residual Galois representation is usually stated.

* The span criterion is unchanged by any field extension `K / k`: the matrices `ρ g` span `M_n(k)`
  exactly when they span `M_n(K)`. It is also unchanged by conjugating `ρ` by a matrix of
  `GL(n, k)`.
* Over an algebraically closed field `K`, Burnside's theorem identifies spanning with
  irreducibility. Hence `ρ` is absolutely irreducible exactly when its extension of scalars to `K`
  is irreducible, for any algebraically closed extension `K`, such as an algebraic closure of `k`.
* In dimension two a proper nonzero subrepresentation is a line, so `ρ` fails to be absolutely
  irreducible exactly when its extension of scalars to an algebraically closed field has an
  invariant line (`MonoidHom.HasInvariantLine`). This is the absolute reducibility of a
  two-dimensional residual representation, tested on any subgroup by restricting `ρ` to it.

An image containing the special linear group gives absolute irreducibility in every positive
dimension. In dimension two, two anticommuting values already suffice away from characteristic
`2`.

## Main results

* `Representation.isAbsolutelyIrreducible_ofGL_iff`: the span criterion for `ofGL ρ`, in terms
  of the matrices `ρ g`.
* `Representation.isAbsolutelyIrreducible_ofGL_map_iff`: absolute irreducibility is preserved and
  reflected by every field extension.
* `Representation.isAbsolutelyIrreducible_ofGL_conj_iff`: absolute irreducibility is invariant
  under conjugation by `GL(n, k)`.
* `Representation.isAbsolutelyIrreducible_ofGL_iff_isIrreducible_map`: `ρ` is absolutely
  irreducible exactly when its extension of scalars to an algebraically closed field is
  irreducible.
* `Representation.isAbsolutelyIrreducible_of_forall_specialLinearGroup_exists`: a representation on
  a nonzero finite-dimensional space `V` is absolutely irreducible if every element of `SL(V)` is
  the action of some element.
* `MonoidHom.isAbsolutelyIrreducible_ofGL_of_mrange_toGL_le` gives absolute irreducibility
  when the image contains the special linear group.
* `MonoidHom.HasInvariantLine.not_isIrreducible_ofGL`: an invariant line rules out irreducibility
  in dimension at least two.
* `MonoidHom.hasInvariantLine_iff_not_isIrreducible_ofGL`: in dimension two, an invariant line
  is the same as reducibility.
* `MonoidHom.HasInvariantLine.exists_isDiag_conj`: in dimension two, a semisimple `ρ` with an
  invariant line is conjugate to a representation by diagonal matrices.
* `MonoidHom.hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL`: in dimension two, `ρ`
  has an invariant line over an algebraically closed extension exactly when it is not absolutely
  irreducible.
* `MonoidHom.HasInvariantLine.not_isAbsolutelyIrreducible_ofGL`: an invariant line over `k` rules
  out absolute irreducibility in dimension at least two.
* `MonoidHom.isAbsolutelyIrreducible_ofGL_of_mul_eq_neg_mul`: anticommuting values give absolute
  irreducibility in dimension two, away from characteristic `2`.

## References

* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)*,
  Duke Math. J. 54 (1987), 179–230, §1.1, p. 180.
* F. Calegari, D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433, §3.1.
-/

public section

open Matrix Module

namespace Representation

variable {G : Type*} [Monoid G] {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-- **The span criterion for a matrix representation.** `ofGL ρ` is absolutely irreducible exactly
when `n` is nonempty and the matrices `ρ g` span `M_n(k)`. -/
theorem isAbsolutelyIrreducible_ofGL_iff {ρ : G →* GL n k} :
    (ofGL ρ).IsAbsolutelyIrreducible ↔
      Nonempty n ∧ Submodule.span k (Set.range fun g ↦ (ρ g : Matrix n n k)) = ⊤ := by
  rw [isAbsolutelyIrreducible_iff, finrank_fintype_fun_eq_card, Fintype.card_pos_iff]
  refine and_congr_right fun _ ↦ ?_
  have hrange : Set.range (ofGL ρ) =
      (toLin' : Matrix n n k ≃ₗ[k] (n → k) →ₗ[k] n → k).toLinearMap ''
        Set.range fun g ↦ (ρ g : Matrix n n k) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun g ↦ ofGL_apply ρ g)
  rw [hrange, Submodule.span_image, Submodule.map_eq_top_iff]

/-- **Absolute irreducibility is invariant under field extension.** For a field extension `K / k`,
the extension of scalars of `ρ` to `K` is absolutely irreducible exactly when `ρ` is. -/
@[simp]
theorem isAbsolutelyIrreducible_ofGL_map_iff {K : Type*} [Field K] [Algebra k K]
    {ρ : G →* GL n k} :
    (ofGL ((GeneralLinearGroup.map (algebraMap k K)).comp ρ)).IsAbsolutelyIrreducible ↔
      (ofGL ρ).IsAbsolutelyIrreducible := by
  simp only [isAbsolutelyIrreducible_ofGL_iff, MonoidHom.comp_apply,
    GeneralLinearGroup.val_map_apply]
  exact and_congr_right fun _ ↦ span_range_map_algebraMap_eq_top_iff

/-- **Absolute irreducibility is invariant under conjugation.** For `P ∈ GL(n, k)`, the
representation `g ↦ P ρ(g) P⁻¹` is absolutely irreducible exactly when `ρ` is, because `P` is an
equivalence between the two. -/
@[simp]
theorem isAbsolutelyIrreducible_ofGL_conj_iff {ρ : G →* GL n k} (P : GL n k) :
    (ofGL ((MulAut.conj P : GL n k →* GL n k).comp ρ)).IsAbsolutelyIrreducible ↔
      (ofGL ρ).IsAbsolutelyIrreducible :=
  (P.ofGLIntertwiner (ρ := ρ) (σ := (MulAut.conj P : GL n k →* GL n k).comp ρ)
    fun g ↦ by simp).isAbsolutelyIrreducible_iff.symm

/-- **Absolute irreducibility is irreducibility over an algebraic closure.** For an algebraically
closed extension `K` of `k`, the representation `ofGL ρ` is absolutely irreducible exactly when its
extension of scalars to `K` is irreducible. -/
theorem isAbsolutelyIrreducible_ofGL_iff_isIrreducible_map {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra k K] {ρ : G →* GL n k} :
    (ofGL ρ).IsAbsolutelyIrreducible ↔
      (ofGL ((GeneralLinearGroup.map (algebraMap k K)).comp ρ)).IsIrreducible := by
  rw [← isAbsolutelyIrreducible_ofGL_map_iff (K := K)]
  exact ⟨IsAbsolutelyIrreducible.isIrreducible, IsIrreducible.isAbsolutelyIrreducible⟩

/-- A representation of a monoid on a nonzero finite-dimensional space `V` is absolutely irreducible
if every automorphism of `V` of determinant one is the action of some element. -/
theorem isAbsolutelyIrreducible_of_forall_specialLinearGroup_exists {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V] {ρ : Representation k G V}
    (h : ∀ A : _root_.SpecialLinearGroup k V, ∃ g, ρ g = (A : V ≃ₗ[k] V)) :
    ρ.IsAbsolutelyIrreducible := by
  -- Read in a basis, the operators `ρ g` include the matrices of determinant one.
  let b := finBasis k V
  refine isAbsolutelyIrreducible_iff.2 ⟨finrank_pos, top_unique ?_⟩
  rw [← Submodule.map_le_map_iff_of_injective (LinearMap.toMatrix b b).injective, Submodule.map_top,
    LinearEquiv.range, ← SpecialLinearGroup.span_range_coe_eq_top, Submodule.map_span,
    ← Set.range_comp]
  refine Submodule.span_mono ?_
  rintro _ ⟨A, rfl⟩
  obtain ⟨g, hg⟩ := h (SpecialLinearGroup.toLin_equiv b A)
  exact ⟨g, by simp [hg, SpecialLinearGroup.toLin_equiv.toLinearMap_eq]⟩

end Representation

namespace MonoidHom

section Field

variable {G : Type*} [Monoid G] {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
  {ρ : G →* GL n K}

/-- A matrix representation of positive dimension whose image contains the special linear
group is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_ofGL_of_mrange_toGL_le [Nonempty n]
    (h : MonoidHom.mrange SpecialLinearGroup.toGL ≤ MonoidHom.mrange ρ) :
    (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  refine Representation.isAbsolutelyIrreducible_of_forall_specialLinearGroup_exists fun A ↦ ?_
  obtain ⟨B, rfl⟩ := (SpecialLinearGroup.toLin_equiv (Pi.basisFun K n)).surjective A
  obtain ⟨g, hg⟩ := MonoidHom.mem_mrange.mp <| h (MonoidHom.mem_mrange.mpr ⟨B, rfl⟩)
  refine ⟨g, ?_⟩
  rw [Representation.ofGL_apply, hg, SpecialLinearGroup.coe_GL_coe_matrix,
    SpecialLinearGroup.toLin_equiv.toLinearMap_eq, Matrix.toLin_eq_toLin']

/-- An invariant line of `ρ` as a subrepresentation of `ofGL ρ`. -/
private theorem hasInvariantLine_iff_exists_subrepresentation :
    ρ.HasInvariantLine ↔
      ∃ W : Subrepresentation (Representation.ofGL ρ), finrank K W.toSubmodule = 1 := by
  rw [hasInvariantLine_iff]
  constructor
  · rintro ⟨W, hW, hρ⟩
    exact ⟨⟨W, fun g v hv ↦ by simpa using hρ g v hv⟩, hW⟩
  · rintro ⟨W, hW⟩
    exact ⟨W.toSubmodule, hW, fun g v hv ↦ by simpa using W.apply_mem_toSubmodule g hv⟩

/-- **An invariant line obstructs irreducibility.** In dimension at least two, a line invariant
under every `ρ g` is a proper nonzero subrepresentation of `ofGL ρ`. -/
theorem HasInvariantLine.not_isIrreducible_ofGL (h : ρ.HasInvariantLine)
    (hn : 1 < Fintype.card n) : ¬ (Representation.ofGL ρ).IsIrreducible := by
  intro hirr
  obtain ⟨W, hW⟩ := hasInvariantLine_iff_exists_subrepresentation.1 h
  rcases hirr.eq_bot_or_eq_top W with rfl | rfl
  · simp [Subrepresentation.toSubmodule_bot] at hW
  · rw [Subrepresentation.toSubmodule_top, finrank_top, finrank_fintype_fun_eq_card] at hW
    omega

/-- **Reducibility in dimension two.** A two-dimensional matrix representation over a field has an
invariant line exactly when it is not irreducible. -/
theorem hasInvariantLine_iff_not_isIrreducible_ofGL (hn : Fintype.card n = 2) :
    ρ.HasInvariantLine ↔ ¬ (Representation.ofGL ρ).IsIrreducible := by
  refine ⟨fun h ↦ h.not_isIrreducible_ofGL (by omega), fun h ↦ ?_⟩
  have hfin : finrank K (n → K) = 2 := by rw [finrank_fintype_fun_eq_card, hn]
  have : Nontrivial (Subrepresentation (Representation.ofGL ρ)) := by
    refine ⟨⊥, ⊤, fun hbt ↦ ?_⟩
    have := congrArg (fun W : Subrepresentation (Representation.ofGL ρ) ↦
      finrank K W.toSubmodule) hbt
    simp [Subrepresentation.toSubmodule_bot, Subrepresentation.toSubmodule_top, hfin] at this
  -- A subrepresentation other than `⊥` and `⊤` has dimension strictly between `0` and `2`.
  obtain ⟨W, hbot, htop⟩ : ∃ W : Subrepresentation (Representation.ofGL ρ), W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra! hW
    exact h ⟨fun W ↦ (eq_or_ne W ⊥).imp_right (hW W)⟩
  refine hasInvariantLine_iff_exists_subrepresentation.2 ⟨W, ?_⟩
  have hpos : finrank K W.toSubmodule ≠ 0 := fun h0 ↦
    hbot (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.1 h0))
  have hlt : finrank K W.toSubmodule < 2 := hfin ▸ Submodule.finrank_lt
    fun htop' ↦ htop (Subrepresentation.toSubmodule_injective htop')
  omega

/-- **A semisimple two-dimensional matrix representation with an invariant line is a sum of two
characters**: the invariant line has an invariant complement, so the matrices `ρ x` become diagonal
in a common basis. -/
theorem HasInvariantLine.exists_isDiag_conj
    [(Representation.ofGL ρ).IsSemisimpleRepresentation] (h : ρ.HasInvariantLine)
    (hn : Fintype.card n = 2) :
    ∃ g : GL n K, ∀ x, (g⁻¹ * ρ x * g).val.IsDiag := by
  obtain ⟨W, hW⟩ := hasInvariantLine_iff_exists_subrepresentation.1 h
  obtain ⟨W', hWW'⟩ := exists_isCompl W
  have hc := Subrepresentation.isCompl_toSubmodule.2 hWW'
  have hW' : finrank K W'.toSubmodule = 1 := by
    have := Submodule.finrank_add_eq_of_isCompl hc
    rw [hW, finrank_fintype_fun_eq_card, hn] at this
    omega
  obtain ⟨⟨v, hv⟩, hv0, hvs⟩ := finrank_eq_one_iff'.1 hW
  obtain ⟨⟨v', hv'⟩, hv0', hvs'⟩ := finrank_eq_one_iff'.1 hW'
  have hli : LinearIndependent K ![v, v'] :=
    (LinearIndependent.pair_iff' fun h ↦ hv0 (Subtype.ext h)).2 fun a ha ↦ hv0' <| Subtype.ext <|
      Submodule.disjoint_def.1 hc.disjoint _ (ha ▸ W.toSubmodule.smul_mem a hv) hv'
  let i := Fintype.equivFinOfCardEq hn
  let b := (basisOfLinearIndependentOfCardEqFinrank hli (by simp [hn])).reindex i.symm
  let e := Pi.basisFun K n
  refine ⟨⟨e.toMatrix b, b.toMatrix e, e.toMatrix_mul_toMatrix_flip b,
    b.toMatrix_mul_toMatrix_flip e⟩, fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := hvs ⟨_, W.apply_mem_toSubmodule x hv⟩
  obtain ⟨c', hc'⟩ := hvs' ⟨_, W'.apply_mem_toSubmodule x hv'⟩
  have hx : (ρ x).val = LinearMap.toMatrix e e (Representation.ofGL ρ x) := by
    rw [Representation.ofGL_apply, LinearMap.toMatrix_eq_toMatrix', toLin'_apply',
      toMatrix'_mulVecLin]
  rw [Units.val_mul, Units.val_mul, Units.inv_mk, hx,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,
    (b.toMatrix_eq_diagonal_iff b _ (![c, c'] ∘ i)).2 fun j ↦ ?_]
  · exact isDiag_diagonal _
  · obtain ⟨j, rfl⟩ := i.symm.surjective j
    fin_cases j
    · simpa [b] using (congrArg Subtype.val hc).symm
    · simpa [b] using (congrArg Subtype.val hc').symm

end Field

section AlgClosed

variable {G : Type*} [Monoid G] {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
  {ρ : G →* GL n k}

/-- **Absolute reducibility in dimension two.** For a two-dimensional matrix representation `ρ`
over a field `k` and an algebraically closed extension `K` of `k`, the extension of scalars of `ρ`
to `K` has an invariant line exactly when `ρ` is not absolutely irreducible. Restricting `ρ` to a
subgroup `H` along `H.subtype` gives the same test for absolute reducibility on `H`. -/
theorem hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL (hn : Fintype.card n = 2)
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K] :
    ((GeneralLinearGroup.map (algebraMap k K)).comp ρ).HasInvariantLine ↔
      ¬ (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  rw [hasInvariantLine_iff_not_isIrreducible_ofGL hn,
    Representation.isAbsolutelyIrreducible_ofGL_iff_isIrreducible_map (K := K)]

/-- **An invariant line obstructs absolute irreducibility.** In dimension at least two, a matrix
representation with an invariant line over `k` is not absolutely irreducible. -/
theorem HasInvariantLine.not_isAbsolutelyIrreducible_ofGL (h : ρ.HasInvariantLine)
    (hn : 1 < Fintype.card n) : ¬ (Representation.ofGL ρ).IsAbsolutelyIrreducible :=
  fun habs ↦ h.not_isIrreducible_ofGL hn habs.isIrreducible

/-- **Anticommuting values give absolute irreducibility.** If two values of a two-dimensional
matrix representation `ρ` over a field of characteristic other than `2` anticommute,
`ρ g * ρ h = -(ρ h * ρ g)`, then `ρ` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_ofGL_of_mul_eq_neg_mul (hn : Fintype.card n = 2)
    (h2 : (2 : k) ≠ 0) {g h : G}
    (hgh : (ρ g : Matrix n n k) * ρ h = -((ρ h : Matrix n n k) * ρ g)) :
    (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  by_contra habs
  refine not_hasInvariantLine_of_mul_eq_neg_mul (g := g) (h := h) ?_ ?_
    ((hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn
      (K := AlgebraicClosure k)).2 habs)
  · rwa [← map_ofNat (algebraMap k (AlgebraicClosure k)), ne_eq,
      FaithfulSMul.algebraMap_eq_zero_iff]
  · simp only [comp_apply, GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply,
      ← map_mul, hgh, map_neg]

end AlgClosed

end MonoidHom
