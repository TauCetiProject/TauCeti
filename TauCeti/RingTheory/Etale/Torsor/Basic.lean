/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.Invariant.Free
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.RingTheory.Etale.FiniteDescent
public import TauCeti.RingTheory.Invariant.Basic

/-!
# Finite étale torsors under a finite group

Let a finite group `G` act on a commutative `A`-algebra `B` by `A`-algebra automorphisms. Then `B`
is a *finite étale `G`-torsor over `A`* (`TauCeti.Algebra.IsFiniteEtaleTorsor G A B`) if `B` is a
finite étale, faithfully flat `A`-algebra and the Galois map

  `B ⊗[A] B → (G → B)`,  `b ⊗ b' ↦ (b * g • b')_g`

(`TauCeti.MulSemiringAction.tensorToPi`) is bijective. Geometrically, `Spec B → Spec A` is a
torsor under the constant finite group scheme `G`: it is finite étale and surjective, and
`Spec B ×_{Spec A} Spec B` is the disjoint union of `|G|` copies of `Spec B`. Faithful flatness is
part of the definition; it excludes the zero algebra over a nonzero ring, which has a bijective
Galois map for every `G`. Over a field, the torsors are the nonzero finite étale algebras with
bijective Galois map, and those that are fields are exactly the finite Galois extensions with
Galois group `G`.

Torsors are stable under base change, so a torsor over `A` gives a torsor over every
`A`-algebra `A'`, for instance over a localization, a residue field or a completion of `A`. A
torsor `B'` under `G'` mapping equivariantly from a torsor `B` under a quotient `G` of `G'` is a
torsor over `B` under the kernel. This splits a torsor along a quotient of its group into two
stages, `A → B` under `G` and `B → B'` under the kernel, as for a tower of Galois extensions.

Finite étale torsors are the levels of the towers of finite étale covers used to split every
finite étale algebra over a ring and to build its universal cover, as in Scholze's construction of
the perfectoid cover of an analytic adic space by a tower of finite étale torsors.

## Main definitions

* `TauCeti.Algebra.IsFiniteEtaleTorsor G A B`: `B` is a finite étale `G`-torsor over `A`.
* `TauCeti.Algebra.IsGaloisAlgebra`: a finite étale torsor over a field.

## Main results

* `TauCeti.Algebra.isFiniteEtaleTorsor_iff`: `B` is a finite étale `G`-torsor over `A` if and only
  if `A → B` is injective, `A` is the ring of invariants, and the action is free, i.e. for each
  `g ≠ 1` the elements `g • b - b` generate the unit ideal (Chase–Harrison–Rosenberg).
* `TauCeti.Algebra.IsFiniteEtaleTorsor.isInvariant`: the ring of invariants of a torsor is `A`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.isGaloisGroup`: over a nonzero ring, `G` is a Galois group
  of `B` over `A` in Mathlib's sense.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.rankAtStalk_eq_card`: a torsor has constant rank `|G|`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.exists_sum_smul_eq_one`: a torsor has an element of trace
  `1`, whatever the order of `G`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.projective`: a torsor is a projective module over the base.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.of_mulEquiv_algEquiv`,
  `TauCeti.Algebra.IsFiniteEtaleTorsor.of_algEquiv`: torsors are invariant under equivariant
  isomorphisms of algebras.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.baseChange`: for every ring map `A → A'`, `A' ⊗[A] B` is a
  `G`-torsor over `A'`, with `G` acting on the right factor.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.of_isPushout`: the same for any base change `B'` of `B`
  along `A → A'` (`Algebra.IsPushout A A' B B'`) with a compatible action of `G`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.of_surjective`: if `B` is a `G`-torsor and `B'` a
  `G'`-torsor over `A`, an `A`-algebra map `B → B'` equivariant along a surjection `π : G' → G`
  makes `B'` a torsor over `B` under the kernel of `π`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.iff_field`: over a field, a torsor is a nonzero finite
  étale algebra with bijective Galois map.
* `TauCeti.Algebra.isGaloisAlgebra_iff`: the field criterion using the Galois map as an
  algebra homomorphism over the base field, via `AlgHom.restrictScalars`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.iff_isGaloisGroup`,
  `TauCeti.Algebra.IsFiniteEtaleTorsor.iff_isGalois`: for a field extension `L / K`, `L` is a
  `G`-torsor over `K` if and only if `G` is a Galois group of `L / K`, if and only if `L / K` is
  Galois and `G` maps isomorphically onto `Gal(L / K)`.

## References

* S. U. Chase, D. K. Harrison and A. Rosenberg, *Galois theory and Galois cohomology of
  commutative rings*, Mem. Amer. Math. Soc. **52** (1965), 15–33, Theorem 1.3.
* P. Scholze, *Étale cohomology of diamonds*, Lemma 15.3 and the proof of Proposition 15.4.
-/

public section

open TensorProduct

namespace TauCeti.Algebra

variable (G A B : Type*) [Group G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B]

/-- `B` is a *finite étale `G`-torsor* over `A`: a finite étale, faithfully flat `A`-algebra whose
Galois map `B ⊗[A] B → (G → B)`, `b ⊗ b' ↦ (b * g • b')_g`, is bijective. Geometrically,
`Spec B → Spec A` is a torsor under the constant finite group scheme `G`. -/
class IsFiniteEtaleTorsor [Finite G] : Prop where
  etale : Algebra.Etale A B
  finite : Module.Finite A B
  faithfullyFlat : Module.FaithfullyFlat A B
  bijective_tensorToPi : Function.Bijective (MulSemiringAction.tensorToPi A B G)

variable {G A B} [Finite G]

namespace IsFiniteEtaleTorsor

/-- The ring of invariants of a finite étale torsor is the base ring. -/
instance isInvariant [h : IsFiniteEtaleTorsor G A B] : Algebra.IsInvariant A B G := by
  have := h.faithfullyFlat
  refine ⟨fun b hb ↦ ?_⟩
  -- An invariant `b` has `b ⊗ 1 = 1 ⊗ b`, because both have Galois image the constant function
  -- `b`, and faithfully flat descent puts such an element in the image of `A`.
  have htmul : b ⊗ₜ[A] (1 : B) = 1 ⊗ₜ[A] b :=
    h.bijective_tensorToPi.1 <| funext fun g ↦ by simp [hb g]
  obtain ⟨a, ha⟩ := (Algebra.IsEffective.of_faithfullyFlat (R := A) (S := B) b).mp
    (by simp [htmul])
  exact ⟨a, ha⟩

end IsFiniteEtaleTorsor

/-- **Chase–Harrison–Rosenberg.** `B` is a finite étale `G`-torsor over `A` if and only if
`A → B` is injective, `A` is the ring of invariants, and the action is free: for each `g ≠ 1` the
elements `g • b - b` generate the unit ideal of `B`. -/
theorem isFiniteEtaleTorsor_iff : IsFiniteEtaleTorsor G A B ↔
    FaithfulSMul A B ∧ Algebra.IsInvariant A B G ∧
      ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤ := by
  refine ⟨fun h ↦ ⟨?_, inferInstance,
    MulSemiringAction.tensorToPi_surjective_iff.mp h.bijective_tensorToPi.2⟩,
    fun ⟨_, _, hG⟩ ↦ ⟨MulSemiringAction.etale hG, MulSemiringAction.moduleFinite hG,
      MulSemiringAction.faithfullyFlat hG, MulSemiringAction.tensorToPi_bijective hG⟩⟩
  have := h.faithfullyFlat
  infer_instance

namespace IsFiniteEtaleTorsor

/-- Over the zero ring, the zero algebra is a finite étale torsor under every finite group. -/
instance (priority := 100) of_subsingleton [Subsingleton A] : IsFiniteEtaleTorsor G A B := by
  have : Subsingleton B := Module.subsingleton A B
  refine isFiniteEtaleTorsor_iff.mpr ⟨⟨fun {_ _} _ ↦ Subsingleton.elim _ _⟩,
    ⟨fun b _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Over a nonzero ring, a finite étale torsor under `G` makes `G` a Galois group of `B` over `A`.
Over the zero ring this fails for every nontrivial `G`, whose action is then not faithful. -/
instance isGaloisGroup [Nontrivial A] [h : IsFiniteEtaleTorsor G A B] : IsGaloisGroup G A B := by
  -- The action is faithful: for a nonidentity element acting trivially, the differences
  -- `g • b - b` would generate the zero ideal rather than the unit ideal.
  obtain ⟨_, _, hG⟩ := isFiniteEtaleTorsor_iff.mp h
  have : Nontrivial B := (FaithfulSMul.algebraMap_injective A B).nontrivial
  refine ⟨⟨fun {g₁ g₂} hg ↦ ?_⟩, inferInstance, inferInstance⟩
  by_contra hne
  have hspan := hG (g₂⁻¹ * g₁) (by rwa [ne_eq, inv_mul_eq_one, eq_comm])
  have h0 : (Set.range fun b : B ↦ (g₂⁻¹ * g₁) • b - b) = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, by simp⟩, ?_⟩
    rintro _ ⟨b, rfl⟩
    simp [mul_smul, hg b]
  rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hspan
  exact bot_ne_top hspan

/-- A finite étale `G`-torsor has rank `|G|` at every prime of the base: its stalk rank
`Module.rankAtStalk` is constantly `Nat.card G`. -/
theorem rankAtStalk_eq_card [h : IsFiniteEtaleTorsor G A B] (p : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) B p = Nat.card G := by
  have := h.faithfullyFlat
  -- The Galois map splits `B` after the faithfully flat base change `A → B`.
  exact congrFun (etale_and_finite_and_rankAtStalk_eq_of_algEquiv_pi
    (AlgEquiv.ofBijective _ h.bijective_tensorToPi)).2.2 p

variable (G A B) in
/-- **A finite étale torsor has an element of trace `1`.** For a finite étale `G`-torsor `B` over
`A`, some `c ∈ B` has `∑ g, g • c = 1`, whatever the order of `G`. -/
theorem exists_sum_smul_eq_one [Fintype G] [IsFiniteEtaleTorsor G A B] :
    ∃ c : B, ∑ g : G, g • c = 1 :=
  MulSemiringAction.exists_sum_smul_eq_one (isFiniteEtaleTorsor_iff.mp ‹_›).2.2

variable (G A B) in
/-- The coordinate ring of a finite étale torsor is a projective module over the base. -/
theorem projective [IsFiniteEtaleTorsor G A B] : Module.Projective A B :=
  have ⟨_, _, hG⟩ := isFiniteEtaleTorsor_iff.mp ‹IsFiniteEtaleTorsor G A B›
  MulSemiringAction.projective hG

/-- **Transport of a torsor along an equivariant isomorphism.** Let `B` be a finite étale
`G`-torsor over `A`, and let a finite group `H` act on an `A`-algebra `C`. An isomorphism of
algebras `e : C ≃ₐ[A] B` that is equivariant along a group isomorphism `φ : H ≃* G`, i.e.
`e (h • c) = φ h • e c`, makes `C` a finite étale `H`-torsor over `A`. -/
theorem of_mulEquiv_algEquiv {H C : Type*} [Group H] [Finite H] [CommRing C] [Algebra A C]
    [MulSemiringAction H C] [SMulCommClass H A C] [h : IsFiniteEtaleTorsor G A B] (φ : H ≃* G)
    (e : C ≃ₐ[A] B) (he : ∀ (k : H) (c : C), e (k • c) = φ k • e c) :
    IsFiniteEtaleTorsor H A C := by
  have := h.etale
  have := h.finite
  have := h.faithfullyFlat
  refine ⟨.of_equiv e.symm, .equiv e.symm.toLinearEquiv, .of_linearEquiv _ _ e.toLinearEquiv, ?_⟩
  -- The Galois map of `B`, read through `e ⊗ e`, is that of `C` composed with `f ↦ e ∘ f ∘ φ⁻¹`.
  let eG : (H → C) ≃ (G → B) := φ.toEquiv.arrowCongr e.toEquiv
  have hadd (f f' : H → C) : eG (f + f') = eG f + eG f' := funext fun _ ↦ map_add e _ _
  have hcomp : ⇑(MulSemiringAction.tensorToPi A B G) ∘ ⇑(Algebra.TensorProduct.congr e e) =
      ⇑eG ∘ ⇑(MulSemiringAction.tensorToPi A C H) := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [Function.comp_apply, map_add, hadd] at hx hy ⊢; rw [hx, hy]
    | tmul c c' => funext g; simp [eG, he]
  rw [← Function.Bijective.of_comp_iff' eG.bijective, ← hcomp]
  exact h.bijective_tensorToPi.comp (Algebra.TensorProduct.congr e e).bijective

/-- A `G`-equivariant isomorphism of algebras carries finite étale `G`-torsors to finite étale
`G`-torsors. -/
theorem of_algEquiv {C : Type*} [CommRing C] [Algebra A C] [MulSemiringAction G C]
    [SMulCommClass G A C] [h : IsFiniteEtaleTorsor G A B] (e : B ≃ₐ[A] C)
    (he : ∀ (g : G) (b : B), e (g • b) = g • e b) : IsFiniteEtaleTorsor G A C :=
  of_mulEquiv_algEquiv (.refl G) e.symm fun g c ↦ by
    rw [AlgEquiv.symm_apply_eq, he, AlgEquiv.apply_symm_apply, MulEquiv.refl_apply]

section BaseChange

variable {A' B' : Type*} [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra A B'] [Algebra A' B']
  [Algebra B B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] [Algebra.IsPushout A A' B B']
  [MulSemiringAction G B'] [SMulCommClass G A' B']

/-- **Base change of a finite étale torsor along a pushout.** Let `B` be a finite étale
`G`-torsor over `A`, and let `B'` be a base change of `B` along `A → A'`
(`Algebra.IsPushout A A' B B'`), on which `G` acts by `A'`-algebra automorphisms compatibly with
its action on `B`. Then `B'` is a finite étale `G`-torsor over `A'`. -/
theorem of_isPushout [h : IsFiniteEtaleTorsor G A B]
    (hG : ∀ (g : G) (b : B), g • algebraMap B B' b = algebraMap B B' (g • b)) :
    IsFiniteEtaleTorsor G A' B' := by
  have := Fintype.ofFinite G
  have := h.faithfullyFlat
  obtain ⟨-, hinv, hfree⟩ := isFiniteEtaleTorsor_iff.mp h
  refine isFiniteEtaleTorsor_iff.mpr ⟨?_, ?_, fun g hg ↦ ?_⟩
  · -- `A' → B' ≃ A' ⊗[A] B` is injective, since `A' ⊗[A] B` is faithfully flat over `A'`.
    refine (faithfulSMul_iff_algebraMap_injective A' B').mpr fun x y hxy ↦
      FaithfulSMul.algebraMap_injective A' (A' ⊗[A] B)
        ((Algebra.IsPushout.equiv A A' B B').injective ?_)
    simpa only [AlgEquiv.commutes] using hxy
  · -- An element of trace `1` in `B` has trace `1` in `B'`, and every trace in `B'` comes from
    -- `A'`, because `B'` is spanned over `A'` by the image of `B`, whose traces come from `A`.
    obtain ⟨c, hc⟩ := MulSemiringAction.exists_sum_smul_eq_one hfree
    refine Algebra.IsInvariant.of_sum_smul_eq_one (c := algebraMap B B' c)
      (by simp [hG, ← map_sum, hc]) fun y ↦ ?_
    induction y using (Algebra.IsPushout.out (R := A) (S := A') (R' := B) (S' := B')).inductionOn
      with
    | tmul b =>
      obtain ⟨a, ha⟩ := hinv.isInvariant _ (smul_sum_smul (G := G) · b)
      refine ⟨algebraMap A A' a, ?_⟩
      simp [hG, ← map_sum, ← ha, ← IsScalarTower.algebraMap_apply]
    | smul s y hy =>
      obtain ⟨a, ha⟩ := hy
      exact ⟨s * a, by simp [Algebra.smul_def, ha, Finset.mul_sum]⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by simp [smul_add, Finset.sum_add_distrib, ha, hb]⟩
  · -- The elements `g • b - b` of `B` generate the unit ideal, hence so do their images.
    rw [eq_top_iff, ← Ideal.map_top (algebraMap B B'), ← hfree g hg, Ideal.map_span,
      Ideal.span_le]
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨algebraMap B B' b, by simp [hG]⟩

end BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.rightMulSemiringAction in
/-- **Base change of a torsor.** For every ring map `A → A'`, the base change `A' ⊗[A] B` of a
finite étale `G`-torsor is a finite étale `G`-torsor over `A'`, with `G` acting on the right
factor (`Algebra.TensorProduct.rightMulSemiringAction`). Geometrically, the pullback of a
`G`-torsor `Spec B → Spec A` along `Spec A' → Spec A` is a `G`-torsor. -/
instance baseChange (A' : Type*) [CommRing A'] [Algebra A A'] [IsFiniteEtaleTorsor G A B] :
    IsFiniteEtaleTorsor G A' (A' ⊗[A] B) :=
  of_isPushout (A := A) (B := B) fun _ _ ↦ rfl

end IsFiniteEtaleTorsor

section Surjective

variable {G' B' : Type*} [Group G'] [CommRing B'] [Algebra A B'] [Algebra B B']
  [IsScalarTower A B B'] [MulSemiringAction G' B'] [SMulCommClass G' A B']

/-- **A torsor over a torsor along a surjection of groups.** Let `B` be a finite étale `G`-torsor
and `B'` a finite étale `G'`-torsor over `A`, let `π : G' → G` be surjective, and let `B → B'` be an
`A`-algebra map equivariant along `π`. Then `B'` is a finite étale torsor over `B` under the kernel
of `π`. In particular `B → B'` is injective and faithfully flat. -/
theorem IsFiniteEtaleTorsor.of_surjective [Finite G'] [hB : IsFiniteEtaleTorsor G A B]
    [hB' : IsFiniteEtaleTorsor G' A B'] {π : G' →* G} (hπs : Function.Surjective π)
    (hπ : ∀ (g : G') (b : B), g • algebraMap B B' b = algebraMap B B' (π g • b)) :
    haveI := smulCommClass_ker hπ
    IsFiniteEtaleTorsor π.ker B B' := by
  classical
  have := smulCommClass_ker hπ
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  have := hB'.faithfullyFlat
  obtain ⟨-, hinv, -⟩ := isFiniteEtaleTorsor_iff.mp hB
  obtain ⟨-, hinv', hfree'⟩ := isFiniteEtaleTorsor_iff.mp hB'
  -- A dual basis `(xᵢ, yᵢ)` of `B`: `∑ i, xᵢ * g • yᵢ` is `1` at `g = 1` and `0` elsewhere.
  obtain ⟨u, hu⟩ := hB.bijective_tensorToPi.2 (Pi.single 1 1)
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset u
  have hS (g : G) : ∑ p ∈ S, p.1 * g • p.2 = (Pi.single 1 1 : G → B) g := by
    simpa using congr_fun hu g
  have hfreeK (k : π.ker) (hk : k ≠ 1) :
      Ideal.span (Set.range fun y : B' ↦ k • y - y) = ⊤ :=
    hfree' k (by simpa using hk)
  -- Summing over the elements of `G'` with trivial image is summing over the kernel.
  have hker (c : B') : (∑ g : G', if π g = 1 then g • c else 0) = ∑ k : π.ker, k • c := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  refine isFiniteEtaleTorsor_iff.mpr ⟨?_, ?_, hfreeK⟩
  · -- If `b ↦ 0` then all translates of `b` map to `0`, so its dual-basis coordinates, which
    -- lie in `A`, map to `0` in `B'`; as `A → B'` is injective they vanish.
    refine (faithfulSMul_iff_algebraMap_injective B B').mpr <|
      (injective_iff_map_eq_zero _).mpr fun b hb ↦ ?_
    have hcoord (p : B × B) : ∑ g : G, g • (p.2 * b) = 0 := by
      obtain ⟨a, ha⟩ := hinv.isInvariant _ (smul_sum_smul (G := G) · (p.2 * b))
      rw [← ha, ← map_zero (algebraMap A B)]
      congr 1
      refine FaithfulSMul.algebraMap_injective A B' ?_
      rw [IsScalarTower.algebraMap_apply A B B', ha, map_sum, map_zero]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      obtain ⟨g', rfl⟩ := hπs g
      rw [smul_mul', map_mul, ← hπ, ← hπ, hb, smul_zero, mul_zero]
    have :=
      (RingHom.id B).sum_mul_sum_smul (MonoidHom.id G) (fun _ _ ↦ rfl) hS b
    simp only [RingHom.id_apply, MonoidHom.id_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, one_smul, hcoord, mul_zero, Finset.sum_const_zero] at this
    exact this.symm
  · -- The trace `∑ k, k • y` over the kernel is `∑ i, xᵢ * ∑ g, g • (yᵢ * y)`, whose
    -- dual-basis coordinates are invariant under `G'` and hence come from `A`.
    obtain ⟨c, hc⟩ := MulSemiringAction.exists_sum_smul_eq_one hfreeK
    refine Algebra.IsInvariant.of_sum_smul_eq_one hc fun y ↦ ?_
    choose a ha using fun p : B × B ↦
      hinv'.isInvariant _ (smul_sum_smul (G := G') · (algebraMap B B' p.2 * y))
    refine ⟨∑ p ∈ S, p.1 * algebraMap A B (a p), ?_⟩
    rw [← hker, ← (algebraMap B B').sum_mul_sum_smul π hπ hS, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ha]

end Surjective

section Field

namespace IsFiniteEtaleTorsor

/-- Over a field, a finite étale `G`-torsor is a nonzero finite étale algebra with bijective Galois
map. The algebra may be disconnected, and the characteristic may divide `|G|`. -/
theorem iff_field (K : Type*) [Field K] [Algebra K B] [SMulCommClass G K B] :
    IsFiniteEtaleTorsor G K B ↔ Nontrivial B ∧ Module.Finite K B ∧ Algebra.Etale K B ∧
      Function.Bijective (MulSemiringAction.tensorToPi K B G) := by
  -- A nonzero module over a field is free, hence faithfully flat.
  refine ⟨fun h ↦ ?_, fun ⟨_, hfin, het, hbij⟩ ↦ ⟨het, hfin, inferInstance, hbij⟩⟩
  have := h.faithfullyFlat
  exact ⟨(FaithfulSMul.algebraMap_injective K B).nontrivial, h.finite, h.etale,
    h.bijective_tensorToPi⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [MulSemiringAction G L]
  [SMulCommClass G K L]

/-- For a field extension `L / K`, `L` is a finite étale `G`-torsor over `K` exactly when `G` is a
Galois group of `L / K`. -/
theorem iff_isGaloisGroup : IsFiniteEtaleTorsor G K L ↔ IsGaloisGroup G K L := by
  -- A nonidentity element moves some `b`, and `g • b - b` is then a unit.
  refine ⟨fun _ ↦ inferInstance, fun h ↦ isFiniteEtaleTorsor_iff.mpr
    ⟨inferInstance, h.isInvariant, fun g hg ↦ ?_⟩⟩
  have := h.faithful
  obtain ⟨b, hb⟩ : ∃ b : L, g • b ≠ b := by
    by_contra! h'
    exact hg (eq_of_smul_eq_smul (α := L) fun b ↦ by rw [h', one_smul])
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨b, rfl⟩) (sub_ne_zero.mpr hb).isUnit

/-- For a field extension `L / K`, `L` is a finite étale `G`-torsor over `K` exactly when `L / K`
is Galois and the action identifies `G` with `Gal(L / K)`. -/
theorem iff_isGalois : IsFiniteEtaleTorsor G K L ↔
    IsGalois K L ∧ Function.Bijective (MulSemiringAction.toAlgAut G K L) := by
  rw [iff_isGaloisGroup]
  exact ⟨fun _ ↦ ⟨IsGaloisGroup.isGalois G K L, (IsGaloisGroup.mulEquivAlgEquiv G K L).bijective⟩,
    fun ⟨_, h⟩ ↦ .of_mulEquiv_algEquiv (MulEquiv.ofBijective _ h) fun _ _ ↦ rfl⟩

/-- A finite Galois extension `L / K` is a finite étale torsor under its Galois group. -/
instance of_isGalois (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] : IsFiniteEtaleTorsor Gal(L/K) K L :=
  iff_isGaloisGroup.mpr inferInstance

end IsFiniteEtaleTorsor

variable (H K A : Type*) [Group H] [Finite H] [Field K] [CommRing A] [Algebra K A]
  [MulSemiringAction H A] [SMulCommClass H K A]

/-- A commutative `K`-algebra `A` with an action of a finite group `H` by
`K`-algebra automorphisms is an `H`-Galois algebra if it is a finite étale
`H`-torsor over the field `K`. See Merkurjev–Scavia, arXiv:2410.12560, §1.2. -/
abbrev IsGaloisAlgebra : Prop := IsFiniteEtaleTorsor H K A

/-- An algebra with an action of a finite group `H` over a field `K` is `H`-Galois exactly
when it is nonzero, finite and étale and its Galois map `a ⊗ b ↦ (h ↦ a * h • b)` is
bijective. See `IsFiniteEtaleTorsor.iff_field` and Stacks Project, Tag 00HQ.

This is not a `simp` lemma: automatic expansion into four conjuncts would hide the
shared torsor predicate. -/
theorem isGaloisAlgebra_iff :
    IsGaloisAlgebra H K A ↔ Nontrivial A ∧ Module.Finite K A ∧ Algebra.Etale K A ∧
      Function.Bijective ((MulSemiringAction.tensorToPi K A H).restrictScalars K) := by
  simpa only [AlgHom.coe_restrictScalars'] using IsFiniteEtaleTorsor.iff_field K

end Field

end TauCeti.Algebra
