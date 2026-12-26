/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Pure
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2
import TauCeti.NumberTheory.WeilNumber.Power
import TauCeti.NumberTheory.WeilNumber.Twist

/-!
# The `sl₂` triple of a pure Weil–Deligne parameter

Let `(φ, N)` be a pure Weil–Deligne parameter with values in an affine group `G` of finite type over
a field `E` of characteristic zero, and let `Φ` be a geometric Frobenius lift. If `N ≠ 0`, then `N`
is the lowering element of an `sl₂` triple `(h, e, N)` in `Lie(G)` whose neutral element `h` is
fixed by `Ad(φ(Φ))` (`TauCeti.GroupWeilDeligneParameter.IsPure.exists_isSl2Triple`). No reductivity
is needed: purity of the composite with the adjoint representation says that the weights of `φ(Φ)`
give a monodromy grading of `ad N`, and a grading of this kind determines the triple.

Let `μ : 𝔾ₘ → G` be the cocharacter of such a triple (`IsSl2Triple.cocharacter`). On a
representation of `G`, `μ(s)` acts on the eigenspace of `h` for the integer `j` by `s ^ j`, and
these eigenspaces grade the monodromy filtration of `N`. So dividing `φ(Φ)` by `μ(q ^ (1 / 2))`
removes the weights: the parameter is pure at `Φ` exactly when `φ(Φ) μ(q ^ (1 / 2))⁻¹` has only
eigenvalues of weight `0`. To avoid the square root of `q`, which need not lie in `E`, this is
stated for the square `φ(Φ) ^ 2 μ(q)⁻¹` relative to `q ^ 2`
(`IsSl2Triple.isGradedPure_basePointsRepresentation_iff`). It turns purity, a condition on the pair
`(φ(Φ), N)`, into a condition of weight `0` on a single point of `G`.

## Main results

* `TauCeti.IsSl2TripleOrZero.isGradedPure_monodromyFiltration_iff`: for an `sl₂` triple `(h, e, f)`
  of endomorphisms, purity on the monodromy filtration of `f` is purity of weight `j` on the
  eigenspace of `h` for every integer `j`.
* `IsSl2Triple.isGradedPure_basePointsRepresentation_iff`: purity of a point on the monodromy
  filtration of the lowering element, in terms of a single point of weight `0`.
* `TauCeti.GroupWeilDeligneParameter.IsPure.exists_isSl2Triple`: the `sl₂` triple of a pure
  parameter.

## References

* D. Ciubotaru, M. Harris, *Geometric local parameters and the purity of discrete series*, §2.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.
-/

public section

open Module TauCeti TauCeti.Cocharacter WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

section Linear

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {h e f φ : End K V} {q : ℝ}

/-- **Purity on the monodromy filtration of an `sl₂` triple.** Let `(h, e, f)` be an `sl₂` triple of
endomorphisms of a finite-dimensional space, or zero, and let `φ` commute with `h`. Then `φ` is pure
of weight `0` on the graded pieces of the monodromy filtration of `f` exactly when it is pure of
weight `j` on the eigenspace of `h` for every integer `j`. -/
theorem TauCeti.IsSl2TripleOrZero.isGradedPure_monodromyFiltration_iff
    (t : IsSl2TripleOrZero h e f) (hφ : Commute φ h) :
    IsGradedPure q 0 f.monodromyFiltration φ ↔
      ∀ j : ℤ, IsPure q j (φ.restrict (p := h.eigenspace (j : K)) (q := h.eigenspace (j : K))
        fun _ hv ↦ Module.End.mapsTo_genEigenspace_of_comm hφ.symm _ _ hv) := by
  have : CharZero K := algebraRat.charZero K
  have hfil : f.monodromyFiltration = fun a ↦ ⨆ j ≤ 0 + a, h.eigenspace ((j : ℤ) : K) := by
    have := t.monodromyFiltration_toEnd_f (K := K) (M := V)
    rw [LieModule.toEnd_module_end] at this
    funext a
    simpa [weightFiltration_def] using congrFun this a
  rw [hfil]
  exact isGradedPure_biSup_le_iff (h.eigenspaces_iSupIndep.comp Int.cast_injective) _

end Linear

namespace IsSl2Triple

universe u w

variable {k H : Type u} [Field k] [Algebra ℚ k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **Purity on the monodromy filtration as a condition of weight `0`.** Let `(h, e, f)` be an `sl₂`
triple in the Lie algebra of an affine group `G`, with cocharacter `μ`, let `x` be a rational point
of `G` with `Ad(x) h = h`, and let `s` be a unit of weight `1` relative to `q ^ 2`, for instance
`s = q`. On a representation of `G`, the point `x` is pure of weight `0` relative to `q` on the
graded pieces of the monodromy filtration of `f` exactly when the point `x ^ 2 μ(s)⁻¹` is pure of
weight `0` relative to `q ^ 2`. -/
theorem isGradedPure_basePointsRepresentation_iff (t : IsSl2Triple h e f)
    {x : WithConv (H →ₐ[k] k)}
    (hx : Derivation.adDerivation k ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm x) h = h)
    {q : ℝ} (hq : 0 ≤ q) {s : kˣ} (hs : IsWeilNumber (q ^ 2) 1 (s : k)) (M : Type w)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    IsGradedPure q 0 (Comodule.differential (R := k) (H := H) (M := M) f).monodromyFiltration
        (Comodule.basePointsRepresentation M x) ↔
      IsPure (q ^ 2) 0 (Comodule.basePointsRepresentation M
        (x ^ 2 * (pointsHom k t.cocharacter s)⁻¹)) := by
  let ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  let G (j : ℤ) := (Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (j : k)
  have tM := t.isSl2TripleOrZero.map (Comodule.differential (R := k) (H := H) (M := M))
  -- The point `x` commutes with `h`, so it preserves the eigenspaces of `h`.
  have hxh : Commute (ρ x) (Comodule.differential (R := k) (H := H) (M := M) h) := by
    have := Comodule.basePointsRepresentation_mul_differential_mul (M := M) x h
    rw [hx] at this
    rw [commute_iff_eq]
    nth_rw 2 [← this]
    rw [mul_assoc _ _ (ρ x), ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hGx (j : ℤ) : ∀ v ∈ G j, ρ x v ∈ G j := fun v hv ↦
    Module.End.mapsTo_genEigenspace_of_comm hxh.symm _ _ hv
  -- On the eigenspace for `j`, the point `x ^ 2 μ(s)⁻¹` acts by `s ^ (-j) • ρ(x) ^ 2`.
  have hact (j : ℤ) {v : M} (hv : v ∈ G j) :
      ρ (x ^ 2 * (pointsHom k t.cocharacter s)⁻¹) v = ((s : k) ^ (-j)) • ρ x (ρ x v) := by
    have h1 := t.basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace M s⁻¹ hv
    rw [map_inv] at h1
    rw [map_mul, mul_apply_eq_comp, h1, map_smul, map_pow, pow_two, mul_apply_eq_comp]
    simp [ρ]
  have hGb (j : ℤ) : G j ≤ (G j).comap (ρ (x ^ 2 * (pointsHom k t.cocharacter s)⁻¹)) :=
    fun v hv ↦ by
      rw [Submodule.mem_comap, hact j hv]
      exact Submodule.smul_mem _ _ (hGx j _ (hGx j v hv))
  have htop : ⨆ j, G j = ⊤ := by
    have := tM.iSup_eigenspace_toEnd_intCast_eq_top (K := k) (M := M)
    rwa [LieModule.toEnd_module_end] at this
  rw [tM.isGradedPure_monodromyFiltration_iff hxh, isPure_iff_forall_isPure_restrict hGb htop]
  refine forall_congr' fun j ↦ ?_
  have hrestrict : (ρ (x ^ 2 * (pointsHom k t.cocharacter s)⁻¹)).restrict (hGb j) =
      ((s : k) ^ (-j)) • (ρ x).restrict (hGx j) ^ 2 :=
    LinearMap.ext fun v ↦ Subtype.ext <| (hact j v.property).trans <| by simp [pow_two]
  have := isPure_smul_iff (F := (ρ x).restrict (hGx j) ^ 2) (n := j) (hs.zpow (-j))
  rw [mul_one, neg_add_cancel] at this
  rw [hrestrict, this, isPure_pow_iff two_ne_zero hq]

end IsSl2Triple

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E H : Type u} {W : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H] {deg : W →* Multiplicative ℤ} {q : ℕ}
  {D : GroupWeilDeligneParameter E W H deg q} {Φ : W}

/-- **The `sl₂` triple of a pure parameter.** Let `(φ, N)` be a pure parameter with `N ≠ 0` and let
`Φ` be a geometric Frobenius lift. Then `N` is the lowering element of an `sl₂` triple `(h, e, N)`
in the Lie algebra of the group such that `Ad(φ(Φ)) h = h`. -/
theorem IsPure.exists_isSl2Triple [Algebra.FiniteType E H] (hD : D.IsPure) (hN : D.N ≠ 0)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    ∃ h e, IsSl2Triple h e D.N ∧ Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ Φ)) h = h := by
  have : CharZero E := algebraRat.charZero E
  have hq := hD.one_lt hΦ
  let _ := Derivation.adjointComodule (R := E) (H := H)
  let T := Derivation.cotangentDualLieEquiv (R := E) (H := H)
  obtain ⟨n, hn⟩ : ∃ n, T n = D.N := ⟨T.symm D.N, T.apply_symm_apply _⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact hN (by rw [← hn, map_zero])
  -- The composite with the adjoint representation is pure, with monodromy `ad N`.
  have hgr := (hD.isPure_algebraicComp
    (Module.Dual E (Bialgebra.CotangentSpace E H))).isMonodromyGrading hΦ
  have hadN : (D.algebraicComp (Module.Dual E (Bialgebra.CotangentSpace E H))).N =
      LieAlgebra.ad E _ n := by
    ext1 y
    rw [algebraicComp_N, Derivation.differential_adjointComodule, ← hn, LieAlgebra.ad_apply]
    simp [T]
  -- The Frobenius lift acts by the automorphism `σ = Ad(φ(Φ))`, and `σ n = q⁻¹ n`.
  let σ := Derivation.basePointsAdjointLieEquiv (D.φ Φ)
  have hT (x) : T (σ x) = Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ Φ)) (T x) := by
    rw [Derivation.basePointsAdjointLieEquiv_apply, Derivation.cotangentDualLieEquiv_apply,
      Derivation.cotangentLinearEquiv_basePointsRepresentation,
      Derivation.adjointRepresentation_apply,
      Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
      Derivation.cotangentDualLieEquiv_apply]
  have hσ (x) : (D.algebraicComp _).r Φ x = σ x := by
    rw [algebraicComp_r, Derivation.basePointsAdjointLieEquiv_apply]
  have hσn : σ n = (q : E)⁻¹ • n := by
    have h : T (σ n) = T ((q : E)⁻¹ • n) := by
      rw [hT, map_smul, hn, D.adDerivation_N, hΦ, toAdd_ofAdd, zpow_neg_one]
    exact T.injective h
  -- So `n` spans the image of a line on which `σ` is pure of weight `-2`.
  have hn2 : n ∈ weightPart (q : ℝ) (-2) ((D.algebraicComp _).r Φ) := by
    have hq2 : IsWeilNumber (q : ℝ) (-2) (q : E)⁻¹ := by
      simpa using isWeilNumber_ratCast_zpow (K := E) (q := (q : ℚ)) (by exact_mod_cast hq) (-1)
    have h := (LinearMap.toSpanSingleton E _ n).map_weightPart_le (q := (q : ℝ)) (n := -2)
      (F := (q : E)⁻¹ • (1 : End E E)) (G := (D.algebraicComp _).r Φ)
      (LinearMap.ext_ring (by simpa using (hσ n).trans hσn))
    rw [weightPart_eq_top_iff.2 (isPure_smul_one hq2)] at h
    exact h ⟨1, Submodule.mem_top, one_smul E n⟩
  rw [hadN] at hgr
  obtain ⟨h, e, t, hh⟩ := exists_isSl2Triple_of_isMonodromyGrading_ad hgr hn2 hn0
  refine ⟨T h, T e, hn ▸ t.mapLieEquiv T, ?_⟩
  rw [← hT]
  exact congrArg T (hh σ.toLieHom _ (inv_ne_zero (by exact_mod_cast (by omega : q ≠ 0))) hσn
    fun x hx ↦ hσ x ▸ weightPart_le_comap hx)

end TauCeti.GroupWeilDeligneParameter
