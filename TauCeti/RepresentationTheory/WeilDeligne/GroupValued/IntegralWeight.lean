/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.EssentiallyTempered
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.IntegralEigenvalue
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Intertwining
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Fixed
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Langlands.ArthurHom.Isogeny
import TauCeti.RepresentationTheory.Langlands.ArthurHom.Weights

/-!
# Integral weights of essentially tempered Weil–Deligne parameters and their lifts

Let `(φ, N)` be a Weil–Deligne parameter with values in an affine group `G₁` over a field `E`, and
let `ι : E → ℂ` be an embedding. Suppose that `(φ, N)` is essentially tempered at `ι`: it is
associated with a homomorphism `ψ` from `W × SL₂` to `G₁` whose restriction to `W` is bounded at `ι`
in the adjoint representation. Suppose also that the Lie algebra of `G₁` has trivial center, as for
the L-group of a semisimple group. This file shows that all `ι`-weights of `φ` are then integers, in
every representation of `G₁`, and that the same holds for every lift of `φ` through an isogeny
`G₂ → G₁`.

The group `G₂` has more representations than `G₁`. A point of `G₂` whose image in `G₁` has integral
`ι`-weights can have half-integral ones, for instance `diag(q ^ (1 / 4), q ^ (-1 / 4))` for
`SL₂ → PGL₂`. The homomorphism `ψ` rules this out. By
`TauCeti.Langlands.ArthurHom.existsUnique_map_eq_of_isIsogeny` it lifts to a homomorphism `ψ'` from
`W × SL₂` to `G₂` with which the given lift of `φ` is associated. The restriction of `ψ'` to `SL₂`
contributes the integral eigenvalues of its neutral element, and the eigenvalues of the restriction
to `W` have absolute value `1` at `ι` on every representation of `G₂`, since some power of each is a
product of eigenvalues in the adjoint representation of `G₁` and their inverses.

The embedding `ι` is fixed throughout. The conclusion concerns absolute values at `ι` only: the
eigenvalues are not claimed to be algebraic numbers, and nothing is claimed at other embeddings. For
Weil numbers see `TauCeti.GroupWeilDeligneParameter.IsPure.isGeometricHom_of_isIsogeny_of_comp`.

The hypothesis on the center cannot be dropped. For the multiplicative group the adjoint
representation is trivial, so every unramified character is essentially tempered at `ι`, but its
`ι`-weights can be arbitrary real numbers.

## Main results

* `TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_map_iff_of_isIsogeny`: isogenies
  preserve and reflect essential temperedness at `ι`.
* `IsEssentiallyTempered.exists_map_iotaWeight_roots_charpoly_eq_of_isIsogeny`: for a lift `φ'` of
  an essentially tempered parameter and a representation of `G₂`, there is one multiset of integers
  `m` such that the `ι`-weights of every `φ'(w)`, with multiplicities, are the `i * deg w` for `i`
  in `m`.
* `TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered.exists_isIotaPure_intCast_of_isIsogeny`
  and `TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered.exists_isIotaPure_intCast`: the
  eigenvalues have integral `ι`-weights, for lifts through isogenies over a finite extension and for
  the parameter itself.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, proof of Theorem 5.4 and footnote 6.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
-/

public section

open CategoryTheory Module TauCeti.Cocharacter TauCeti.Langlands WithConv

attribute [local instance] Derivation.adjointComodule

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E : Type u} [Field E] {W W' : Type*} [Group W] [TopologicalSpace W] [Group W']
  {H₁ H₂ : _root_.CommHopfAlgCat.{u} E} {deg : W →* Multiplicative ℤ}
  {deg' : W' →* Multiplicative ℤ} {q : ℕ} {f : H₁ ⟶ H₂} {ι : E →+* ℂ}

/-- **Isogenies preserve and reflect essential temperedness.** Let `f : G₂ → G₁` be an isogeny of
affine groups of finite type. A Weil–Deligne parameter with values in `G₂` is essentially tempered
at `ι` exactly when its image in `G₁` is. The kernel of `f` need not be central. -/
theorem isEssentiallyTempered_map_iff_of_isIsogeny [SeparatelyContinuousMul W]
    [Algebra.FiniteType E H₁] [Module.Finite E (Bialgebra.CotangentSpace E H₂)]
    {D : GroupWeilDeligneParameter E W H₂ deg q} (hf : CommHopfAlgCat.IsIsogeny f) :
    (D.map f.hom).IsEssentiallyTempered ι ↔ D.IsEssentiallyTempered ι := by
  have := ι.charZero
  have hbij := hf.dualCotangentMap_bijective_of_charZero
  -- The isogeny identifies the adjoint representations.
  have hAd (ψ : ArthurHom W H₂) :
      Representation.IsIotaBounded ι ((Comodule.basePointsRepresentation (H := H₂)
        (Dual E (Bialgebra.CotangentSpace E H₂))).comp ψ.weil) ↔
      Representation.IsIotaBounded ι ((Comodule.basePointsRepresentation (H := H₁)
        (Dual E (Bialgebra.CotangentSpace E H₁))).comp (ψ.map f).weil) := by
    have hu : ⇑(f.hom.dualCotangentIntertwiner.res ψ.weil) = Derivation.dualCotangentMap f.hom :=
      (Representation.IntertwiningMap.coe_res _ _).trans
        (funext f.hom.dualCotangentIntertwiner_apply)
    rw [ArthurHom.weil_map, ← MonoidHom.comp_assoc]
    exact ⟨fun h ↦ h.of_surjective _ (hu ▸ hbij.surjective),
      fun h ↦ h.of_injective _ (hu ▸ hbij.injective)⟩
  simp only [isEssentiallyTempered_iff_exists]
  constructor
  · rintro ⟨ψ, χ, hχ, hψ, hD, hb⟩
    obtain ⟨ψ', ⟨rfl, hφ⟩, -⟩ := ψ.existsUnique_map_eq_of_isIsogeny hf χ D.φ <| by
      rw [← ofArthurHom_φ ψ χ hχ hψ, ← hD]
      exact (MonoidHom.ext fun w ↦ map_φ f.hom D w).symm
    refine ⟨ψ', χ, hχ, hφ ▸ D.isOpen_ker, GroupWeilDeligneParameter.ext
      (hφ.symm.trans (ofArthurHom_φ ..).symm) ?_, (hAd ψ').2 hb⟩
    refine (hf.derivationCompLieHom_bijective_of_etaleKernel (B := E)
      hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero).injective ?_
    rw [derivationCompLieHom_apply, derivationCompLieHom_apply, ← map_N, hD, ofArthurHom_N,
      ofArthurHom_N, ArthurHom.nilpotent_map]
  · rintro ⟨ψ, χ, hχ, hψ, rfl, hb⟩
    exact ⟨ψ.map f, χ, hχ, _, map_ofArthurHom ψ χ hχ hψ f, (hAd ψ).1 hb⟩

/-- Let `Lie(G₁)` have trivial center, and let `g` be a point of `G₂` whose image under an isogeny
`G₂ → G₁` has eigenvalues of absolute value `1` at `ι` in the adjoint representation. Then the
eigenvalues of `g` on every representation of `G₂` have absolute value `1` at `ι`. -/
private theorem norm_eq_one_of_hasEigenvalue_of_isIsogeny [IsAlgClosed E] [Algebra.FiniteType E H₁]
    (hf : CommHopfAlgCat.IsIsogeny f)
    (hZ : LieAlgebra.center E (Dual E (Bialgebra.CotangentSpace E H₁)) = ⊥)
    {g : WithConv (H₂ →ₐ[E] E)}
    (hg : ∀ c, End.HasEigenvalue (Comodule.basePointsRepresentation (H := H₁)
      (Dual E (Bialgebra.CotangentSpace E H₁)) (BialgHom.mapDomain f.hom g)) c → ‖ι c‖ = 1)
    {M : Type*} [AddCommGroup M] [Module E M] [Comodule E H₂ M] {α : E}
    (hα : End.HasEigenvalue (Comodule.basePointsRepresentation (H := H₂) M g) α) : ‖ι α‖ = 1 := by
  simp only [← Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation] at hg hα
  -- A power of `α` is an eigenvalue of the image of `g` on a representation of `G₁`.
  obtain ⟨n, hn, N, -, hN⟩ :=
    Comodule.exists_pow_hasEigenvalue_endOfPoint_mapDomain hf.finite.to_isIntegral g hα
  have h := Comodule.norm_eq_one_of_hasEigenvalue_of_differential_injective
    (differential_adjointComodule_injective_iff.2 hZ) ι _ hg hN
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by simpa using h)

/-- **The `ι`-weights of lifts of essentially tempered parameters.** Let `(φ, N)` be a parameter
with values in `G₁` that is essentially tempered at `ι`, and suppose that the Lie algebra of `G₁`
has trivial center. Let `j : W' → W` be a homomorphism, for instance the inclusion of the Weil group
of a finite extension, and let `φ'` be a lift of `φ ∘ j` through an isogeny `G₂ → G₁`. Then for
every finite-dimensional representation of `G₂` there is a multiset of integers `m` such that, for
every `w`, the `ι`-weights of `φ'(w)` relative to `q`, with multiplicities, are the numbers
`i * deg (j w)` for `i` in `m`. No continuity of `j` or `φ'` is needed. -/
theorem IsEssentiallyTempered.exists_map_iotaWeight_roots_charpoly_eq_of_isIsogeny
    [IsAlgClosed E] [Algebra.FiniteType E H₁] {D : GroupWeilDeligneParameter E W H₁ deg q}
    (hD : D.IsEssentiallyTempered ι)
    (hZ : LieAlgebra.center E (Dual E (Bialgebra.CotangentSpace E H₁)) = ⊥)
    (hf : CommHopfAlgCat.IsIsogeny f) {j : W' →* W} {φ' : W' →* WithConv (H₂ →ₐ[E] E)}
    (hlift : ∀ w, BialgHom.mapDomain f.hom (φ' w) = D.φ (j w)) (M : Type*) [AddCommGroup M]
    [Module E M] [Comodule E H₂ M] [FiniteDimensional E M] :
    ∃ m : Multiset ℤ, ∀ w, (Comodule.basePointsRepresentation (H := H₂) M
      (φ' w)).charpoly.roots.map (iotaWeight ι q) =
        m.map fun i : ℤ ↦ (i * (deg (j w)).toAdd : ℝ) := by
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := isEssentiallyTempered_iff_exists.1 hD
  have := ι.charZero
  -- The homomorphism `ψ ∘ j` lifts to `G₂`.
  obtain ⟨ψ', ⟨hψ', rfl⟩, -⟩ := (ψ.comp j).existsUnique_map_eq_of_isIsogeny hf (χ.comp j) φ' <| by
    rw [ArthurHom.langlandsHom_comp, ← ofArthurHom_φ ψ χ hχ hψ]
    exact MonoidHom.ext hlift
  -- The image in `G₁` of the lifted Weil part is bounded at `ι` in the adjoint representation.
  have hw (w : W') (c : E) (hc : End.HasEigenvalue (Comodule.basePointsRepresentation (H := H₁)
      (Dual E (Bialgebra.CotangentSpace E H₁)) (BialgHom.mapDomain f.hom (ψ'.weil w))) c) :
      ‖ι c‖ = 1 := by
    have h : BialgHom.mapDomain f.hom (ψ'.weil w) = ψ.weil (j w) := by
      simpa using DFunLike.congr_fun (congrArg ArthurHom.weil hψ') w
    exact hb.norm_eq_one_of_hasEigenvalue (w := j w)
      (by simpa only [MonoidHom.comp_apply, h] using hc)
  by_cases hq : q = 0 ∨ q = 1
  · -- For `q = 0` and `q = 1` all `ι`-weights are zero.
    refine ⟨Multiset.replicate (finrank E M) 0, fun w ↦ ?_⟩
    have h0 : iotaWeight ι q = fun _ : E ↦ (0 : ℝ) := by
      funext α
      rcases hq with rfl | rfl <;> simp [iotaWeight_def]
    rw [h0, Multiset.map_const', Multiset.map_replicate, IsAlgClosed.card_roots_eq_natDegree,
      LinearMap.charpoly_natDegree]
    simp
  push Not at hq
  refine ⟨∑ᶠ i, Multiset.replicate (finrank E (ψ'.cocharacter.cocharacterWeightSpace M i)) i,
    fun w ↦ ?_⟩
  have hχw : IsIotaPure ι q (deg (j w)).toAdd (algebraMap E E (χ.comp j w)) := by
    simpa using isIotaPure_of_sq_eq_zpow (ι := ι) (q := (q : ℚ))
      (by exact_mod_cast Nat.pos_of_ne_zero hq.1) (by exact_mod_cast hq.2)
      (by simpa using hχ (j w))
  have h := ψ'.map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom_of_isIotaPure
    (χ.comp j) w M hχw fun α hα ↦ by
    rw [Polynomial.aroots_def, Algebra.algebraMap_self, Polynomial.map_id] at hα
    have h1 := norm_eq_one_of_hasEigenvalue_of_isIsogeny hf hZ (hw w)
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots hα))
    exact ⟨fun h0 ↦ by simp [h0] at h1, by simp [iotaWeight_def, h1]⟩
  rw [Polynomial.aroots_def, Algebra.algebraMap_self, Polynomial.map_id] at h
  rw [h, ← Multiset.coe_mapAddMonoidHom, AddMonoidHom.map_finsum]
  · simp
  · exact (ψ'.cocharacter.finite_support_finrank_cocharacterWeightSpace M).subset fun i hi h0 ↦
      hi (by simp [h0])

/-- **Lifts of essentially tempered parameters have integral `ι`-weights.** Let `(φ, N)` be a
parameter with values in `G₁` that is essentially tempered at `ι`, and suppose that the Lie algebra
of `G₁` has trivial center. Let `j : W' → W` be a homomorphism that multiplies degrees by `n`,
for instance the inclusion of the Weil group of a finite extension of residue degree `n`, and let
`φ'` be a lift of `φ ∘ j` through an isogeny `G₂ → G₁`. Then on every representation of `G₂` the
eigenvalues of every `φ'(w)` have integral `ι`-weights relative to `q ^ n`. -/
theorem IsEssentiallyTempered.exists_isIotaPure_intCast_of_isIsogeny [IsAlgClosed E]
    [Algebra.FiniteType E H₁] {D : GroupWeilDeligneParameter E W H₁ deg q}
    (hD : D.IsEssentiallyTempered ι)
    (hZ : LieAlgebra.center E (Dual E (Bialgebra.CotangentSpace E H₁)) = ⊥)
    (hf : CommHopfAlgCat.IsIsogeny f) {j : W' →* W} {n : ℕ}
    (hdeg : ∀ w, (deg (j w)).toAdd = n * (deg' w).toAdd) {φ' : W' →* WithConv (H₂ →ₐ[E] E)}
    (hlift : ∀ w, BialgHom.mapDomain f.hom (φ' w) = D.φ (j w)) {M : Type*} [AddCommGroup M]
    [Module E M] [Comodule E H₂ M] {w : W'} {α : E}
    (hα : End.HasEigenvalue (Comodule.basePointsRepresentation (H := H₂) M (φ' w)) α) :
    ∃ i : ℤ, IsIotaPure ι ((q : ℝ) ^ n) i α := by
  have hα0 : α ≠ 0 := Comodule.ne_zero_of_hasEigenvalue_basePointsRepresentation hα
  -- Relative to `q ^ 0 = 1` all `ι`-weights are zero.
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, hα0, by simp [iotaWeight_def]⟩
  -- An eigenvector lies in a finite-dimensional subrepresentation.
  obtain ⟨x, hx⟩ := hα.exists_hasEigenvector
  obtain ⟨N, hN, hxN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := E) (C := H₂) x
  have : Module.Finite E N := hN
  have hαN : End.HasEigenvalue (Comodule.basePointsRepresentation (H := H₂) N (φ' w)) α :=
    End.hasEigenvalue_of_hasEigenvector (x := ⟨x, hxN⟩)
      ⟨End.mem_eigenspace_iff.2 (Subtype.ext <|
        (N.coe_basePointsRepresentation _ _).trans hx.apply_eq_smul),
        fun h ↦ hx.2 (congrArg Subtype.val h)⟩
  obtain ⟨m, hm⟩ := hD.exists_map_iotaWeight_roots_charpoly_eq_of_isIsogeny hZ hf hlift N
  have hmem := Multiset.mem_map_of_mem (iotaWeight ι q)
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).2
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).1 hαN))
  rw [hm] at hmem
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hmem
  refine ⟨i * (deg' w).toAdd, (isIotaPure_pow_left_iff hn).2 ⟨hα0, ?_⟩⟩
  rw [← hi, hdeg]
  push_cast
  ring

/-- **Essentially tempered parameters have integral `ι`-weights.** Let `(φ, N)` be a parameter with
values in an affine group `G` of finite type that is essentially tempered at `ι`, and suppose that
the Lie algebra of `G` has trivial center. Then on every representation of `G` the eigenvalues of
every `φ(w)` have integral `ι`-weights relative to `q`. -/
theorem IsEssentiallyTempered.exists_isIotaPure_intCast [IsAlgClosed E] [Algebra.FiniteType E H₁]
    {D : GroupWeilDeligneParameter E W H₁ deg q} (hD : D.IsEssentiallyTempered ι)
    (hZ : LieAlgebra.center E (Dual E (Bialgebra.CotangentSpace E H₁)) = ⊥) {M : Type*}
    [AddCommGroup M] [Module E M] [Comodule E H₁ M] {w : W} {α : E}
    (hα : End.HasEigenvalue (Comodule.basePointsRepresentation (H := H₁) M (D.φ w)) α) :
    ∃ i : ℤ, IsIotaPure ι q i α := by
  simpa using hD.exists_isIotaPure_intCast_of_isIsogeny hZ (CommHopfAlgCat.isIsogeny_id H₁)
    (deg' := deg) (j := MonoidHom.id W) (n := 1) (by simp) (fun w ↦ by simp) hα

end TauCeti.GroupWeilDeligneParameter
