/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Permutation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The higher cross effects of group homology vanish

Let `G = G₁ × ⋯ × G_m`, and for a set `I` of indices let `E_I : G → G` be the endomorphism that
replaces the coordinates in `I` by `1`. If `m > n`, then

`∑_I (-1)^|I| (E_I)_* = 0` on `Hₙ(G, k)`,

where `I` runs over all sets of indices. In the language of Eilenberg and Mac Lane, `Hₙ(-, k)` is a
functor of degree at most `n` on groups. For instance, on `H₁` it says that the class of
`(g₁, g₂)` is the sum of those of `(g₁, 1)` and `(1, g₂)`.

This file proves a version which also covers semidirect products `(∏ i, U_i) ⋊ L`, with `E_I`
replacing the coordinates in `I` by `1` and fixing `L`. What is used of the group `G` and the
endomorphisms `E_I` is that `E_(I ∪ {i}) = E_i ∘ E_I` for `i ∉ I`, and that there are
subgroups `K_i` (the elements with `i`-th coordinate `1`) such that `E_i` is the identity on
`K_i`, and `E_I(g) ∈ g K_i` for all `g` if `i ∉ I`. The coefficients may be any representation
on which the `E_I` act trivially.

The proof is by induction on `n`, by dimension shifting along `0 ⟶ N ⟶ k[G/K_i] ⊗ A ⟶ A ⟶ 0`. By
Shapiro's lemma, `Hₙ(G, k[G/K_i] ⊗ A) ⟶ Hₙ(G, A)` has the same image as `Hₙ(K_i, A)`, and `E_i` is
the identity on it. The connecting map to `Hₙ₋₁(G, N)` commutes with the `E_I` for `i ∉ I`.

Applied to the scalars of a module over a ring with many units, this gives the acyclicity theorems
of `TauCeti.RepresentationTheory.Homological.GroupHomology.ScalarAcyclicity`.

## Main results

* `TauCeti.groupHomology.sum_powerset_map_eq_zero`: the vanishing theorem.
* `TauCeti.groupHomology.map_trivial_eq_add_of_mul`: on `H₁` with trivial coefficients, the map
  induced by a homomorphism `x ↦ f x * g x` is the sum of the maps induced by `f` and `g`.

## References

* S. Eilenberg, S. Mac Lane, *On the groups H(Π, n), II*, Ann. of Math. 60 (1954), 49–139,
  Chapter II (cross effects and the degree of a functor).
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–7 (Shapiro's lemma and dimension shifting).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MulAction Rep
open scoped Finset

universe u

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G]

/-- If `ρ(f(g)) = ρ(g)` for an endomorphism `f` of `G`, the identity is a morphism `A ⟶ Res_f A`. -/
private def selfRes (f : G →* G) (A : Rep.{u} k G) (h : ∀ g, A.ρ (f g) = A.ρ g) : A ⟶ res f A :=
  Representation.IsIntertwiningMap.toRes (φ := LinearMap.id) ⟨fun g v ↦ by simp [h]⟩

private theorem selfRes_hom_toLinearMap (f : G →* G) (A : Rep.{u} k G)
    (h : ∀ g, A.ρ (f g) = A.ρ g) : (selfRes f A h).hom.toLinearMap = LinearMap.id :=
  Representation.IsIntertwiningMap.toRes_hom_toLinearMap _

/-- The morphisms `selfRes f A` are natural in `A`. -/
private theorem selfRes_naturality (f : G →* G) {A B : Rep.{u} k G}
    (hA : ∀ g, A.ρ (f g) = A.ρ g) (hB : ∀ g, B.ρ (f g) = B.ρ g) (ψ : A ⟶ B) :
    selfRes f A hA ≫ (resFunctor f).map ψ = ψ ≫ selfRes f B hB := by
  ext v
  simp [selfRes]

/-- If the values of `D` lie in the image of `Hₙ(G, k[X] ⊗ A) ⟶ Hₙ(G, A)`, for a transitive
`G`-set `X`, they are fixed by the endomorphisms of `G` that are the identity on the stabilizer of
a point: by Shapiro's lemma they come from the homology of the stabilizer. -/
private theorem comp_map_eq_self {X : Type u} [MulAction G X] [IsPretransitive G X]
    {A : Rep.{u} k G} (x : X) {f : G →* G} (hf : ∀ g ∈ stabilizer G x, f g = g)
    (φ : A ⟶ res f A) (hφ : φ.hom.toLinearMap = LinearMap.id) {n : ℕ}
    (D : groupHomology A n ⟶ groupHomology A n)
    (hD : ∀ a, ∃ y, map (MonoidHom.id G) (permutationAugmentationTensor X A) n y = D a) :
    D ≫ map f φ n = D := by
  have h : map (MonoidHom.id G) (permutationAugmentationTensor X A) n ≫ map f φ n =
      map (MonoidHom.id G) (permutationAugmentationTensor X A) n := by
    refine (cancel_epi (map (stabilizer G x).subtype (stabilizerSingleTensorHom x A) n)).1 ?_
    rw [map_stabilizerSingleTensorHom_comp_map_permutationAugmentationTensor_assoc,
      map_stabilizerSingleTensorHom_comp_map_permutationAugmentationTensor, ← map_comp]
    refine map_congr (MonoidHom.ext fun g ↦ ?_) ?_ n
    · exact hf _ g.property
    · rw [Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap, hφ]
      -- both sides are now composites of identities of the underlying module of `A`
      rfl
  ext a
  obtain ⟨y, hy⟩ := hD a
  rw [ModuleCat.comp_apply, ← hy]
  exact congr($h y)

/-- The kernel of `k[X] ⊗ A ⟶ A`, as a short exact sequence. This is `ShortComplex.kernelSequence`,
written out so that its terms are visible to `rw`. -/
private abbrev permSES (X : Type u) [MulAction G X] (A : Rep.{u} k G) :
    ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (kernel.ι (permutationAugmentationTensor X A)) (permutationAugmentationTensor X A)
    (kernel.condition _)

private theorem permSES_shortExact {X : Type u} [MulAction G X] (A : Rep.{u} k G) (x : X) :
    (permSES X A).ShortExact :=
  have : Nonempty X := ⟨x⟩
  kernelSequence_shortExact (permutationAugmentationTensor X A)

/-- An endomorphism of `G` acting trivially on `X` and on `A` does so on `k[X] ⊗ A`. -/
private theorem ρ_ofMulAction_tensor {X : Type u} [MulAction G X] (A : Rep.{u} k G) (f : G →* G)
    (hX : ∀ g (x : X), f g • x = g • x) (hA : ∀ g, A.ρ (f g) = A.ρ g) (g : G) :
    (Rep.ofMulAction k G X ⊗ A).ρ (f g) = (Rep.ofMulAction k G X ⊗ A).ρ g := by
  have h : (Rep.ofMulAction k G X).ρ (f g) = (Rep.ofMulAction k G X).ρ g :=
    (MonoidAlgebra.basis X k).ext fun x ↦ by simp [hX]
  rw [tensor_ρ, Representation.tprod_apply, Representation.tprod_apply, h, hA]

/-- An endomorphism of `G` acting trivially on `X` and on `A` does so on the kernel of
`k[X] ⊗ A ⟶ A`. -/
private theorem ρ_permSES_X₁ {X : Type u} [MulAction G X] (A : Rep.{u} k G) (f : G →* G)
    (hX : ∀ g (x : X), f g • x = g • x) (hA : ∀ g, A.ρ (f g) = A.ρ g) (g : G) :
    (permSES X A).X₁.ρ (f g) = (permSES X A).X₁.ρ g := by
  have hinj : Function.Injective (permSES X A).f.hom :=
    (Rep.mono_iff_injective _).1
      (inferInstanceAs (Mono (kernel.ι (permutationAugmentationTensor X A))))
  refine LinearMap.ext fun a ↦ hinj ?_
  rw [hom_comm_apply, hom_comm_apply, ρ_ofMulAction_tensor A f hX hA]

/-- The connecting map of `0 ⟶ I ⟶ k[X] ⊗ A ⟶ A ⟶ 0` commutes with the endomorphisms of `G`
acting trivially on `X` and on `A`. -/
private theorem δ_permSES_naturality {X : Type u} [MulAction G X] (A : Rep.{u} k G) (x : X)
    (f : G →* G) (hX : ∀ g (x : X), f g • x = g • x) (hA : ∀ g, A.ρ (f g) = A.ρ g) (n : ℕ) :
    δ (permSES_shortExact A x) (n + 1) n rfl ≫ map f (selfRes f _ (ρ_permSES_X₁ A f hX hA)) n =
      map f (selfRes f A hA) (n + 1) ≫ δ (permSES_shortExact A x) (n + 1) n rfl :=
  δ_naturality f (permSES_shortExact A x) (permSES_shortExact A x)
    { τ₁ := selfRes f _ (ρ_permSES_X₁ A f hX hA)
      τ₂ := selfRes f _ (ρ_ofMulAction_tensor A f hX hA)
      τ₃ := selfRes f A hA
      comm₁₂ := selfRes_naturality f _ _ _
      comm₂₃ := selfRes_naturality f _ _ _ } (n + 1) n rfl

section Sum

variable {ι : Type*} [DecidableEq ι] {A : Rep.{u} k G} {E : Finset ι → G →* G}
  {φ : ∀ I, A ⟶ res (E I) A}

/-- If `E_(insert s I) = E_s ∘ E_I`, the alternating sum over the subsets of `insert s T` is the
alternating sum over the subsets of `T`, followed by `1 - E_s`. -/
private theorem sum_powerset_insert_map (hφ : ∀ I, (φ I).hom.toLinearMap = LinearMap.id) {s : ι}
    {T : Finset ι} (hsT : s ∉ T) (hE : ∀ I, s ∉ I → E (insert s I) = (E {s}).comp (E I)) (n : ℕ) :
    ∑ I ∈ (insert s T).powerset, (-1 : ℤ) ^ #I • map (E I) (φ I) n =
      (∑ I ∈ T.powerset, (-1 : ℤ) ^ #I • map (E I) (φ I) n) -
        (∑ I ∈ T.powerset, (-1 : ℤ) ^ #I • map (E I) (φ I) n) ≫ map (E {s}) (φ {s}) n := by
  rw [Finset.sum_powerset_insert hsT, sub_eq_add_neg, Preadditive.sum_comp,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun I hI ↦ ?_)
  have hsI : s ∉ I := fun h ↦ hsT (Finset.mem_powerset.1 hI h)
  rw [Finset.card_insert_of_notMem hsI, pow_succ, mul_neg_one, neg_smul,
    Preadditive.zsmul_comp, ← map_comp]
  refine congrArg _ (congrArg _ (map_congr (hE I hsI) ?_ _))
  rw [Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap, hφ, hφ, hφ]
  -- both sides are now composites of identities of the underlying module of `A`
  rfl

omit [DecidableEq ι] in
private theorem ρ_apply_eq_of_hom_eq_id (hφ : ∀ I, (φ I).hom.toLinearMap = LinearMap.id)
    (I : Finset ι) (g : G) : A.ρ (E I g) = A.ρ g := by
  have h := Rep.isIntertwiningMap_hom_res (φ I)
  rw [hφ I] at h
  exact LinearMap.ext fun v ↦ by simpa using (h.isIntertwining g v).symm

/-- The connecting map of `0 ⟶ N ⟶ k[X] ⊗ A ⟶ A ⟶ 0` carries the alternating sum over the subsets
of `T` for `A` to the one for `N`, if `E_I` acts trivially on `X` for every `I` without the element
`s`. As `E_I` need not act on `N` for the other `I`, the sum for `N` is over the `E_(I \ {s})`. -/
private theorem sum_powerset_map_comp_δ (hφ : ∀ I, (φ I).hom.toLinearMap = LinearMap.id) {s : ι}
    {T : Finset ι} (hsT : s ∉ T) {X : Type u} [MulAction G X] (x : X)
    (hX : ∀ I, s ∉ I → ∀ g (x : X), E I g • x = g • x) (n : ℕ) :
    (∑ I ∈ T.powerset, (-1 : ℤ) ^ #I • map (E I) (φ I) (n + 1)) ≫
        δ (permSES_shortExact A x) (n + 1) n rfl =
      δ (permSES_shortExact A x) (n + 1) n rfl ≫
        ∑ I ∈ T.powerset, (-1 : ℤ) ^ #I • map (E (I.erase s)) (selfRes (E (I.erase s)) _
          (ρ_permSES_X₁ A _ (hX _ (Finset.notMem_erase s I))
            (ρ_apply_eq_of_hom_eq_id hφ _))) n := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hsI : I.erase s = I := Finset.erase_eq_of_notMem fun h ↦ hsT (Finset.mem_powerset.1 hI h)
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, δ_permSES_naturality A x _
    (hX _ (Finset.notMem_erase s I)) (ρ_apply_eq_of_hom_eq_id hφ _)]
  exact congrArg _ (congrArg (· ≫ _) (map_congr (by rw [hsI])
    (by rw [hφ, selfRes_hom_toLinearMap]) _))

/-- **Higher cross effects of group homology vanish.** Let `(E_I)`, for the finite subsets `I` of
`ι`, be endomorphisms of a group `G` with `E_(I ∪ {i}) = E_i ∘ E_I` for `i ∈ S` and `i ∉ I`. Let
`K_i` be subgroups of `G` such that `E_i` is the identity on `K_i`, and such that `E_I(g)`, for
`i ∉ I` and `g ∈ G`, lies in the coset `g K_i`. Then for every representation `A` of `G`
with `ρ(E_I(g)) = ρ(g)`, and every finite set `S` with more than `n` elements,
`∑_(I ⊆ S) (-1)^|I| (E_I)_* = 0` on `Hₙ(G, A)`.

The typical case is a product `G = ∏ i, G_i`, where `E_I` replaces the coordinates in `I` by `1` and
`K_i` is the kernel of the `i`-th projection. The morphisms `φ I` are the identity of `A`, seen as
a morphism `A ⟶ Res_(E_I) A`; they exist exactly when `ρ(E_I(g)) = ρ(g)`. -/
theorem sum_powerset_map_eq_zero (K : ι → Subgroup G) {n : ℕ} (S : Finset ι)
    (hE : ∀ i ∈ S, ∀ I, i ∉ I → E (insert i I) = (E {i}).comp (E I))
    (hK : ∀ i ∈ S, ∀ g ∈ K i, E {i} g = g)
    (hN : ∀ i ∈ S, ∀ I, i ∉ I → ∀ g, g⁻¹ * E I g ∈ K i)
    (hφ : ∀ I, (φ I).hom.toLinearMap = LinearMap.id) (hn : n < #S) :
    ∑ I ∈ S.powerset, (-1 : ℤ) ^ #I • map (E I) (φ I) n = 0 := by
  -- Remove an element `s` of `S`, and let `D` be the alternating sum for `T = S \ {s}`. The sum for
  -- `S` is `D ≫ (1 - E_s)`, so it is enough that `D` lands in the image of `Hₙ(G, k[G/K_s] ⊗ A)`.
  induction n generalizing A S E with
  | zero =>
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 hn
    rw [← Finset.insert_erase hs, sum_powerset_insert_map hφ (Finset.notMem_erase s S) (hE s hs)]
    rw [comp_map_eq_self ((1 : G) : G ⧸ K s) (by simpa using hK s hs) _ (hφ _) _
      fun a ↦ (ModuleCat.epi_iff_surjective _).1 inferInstance _, sub_self]
  | succ n ih =>
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨T, hsT, rfl⟩ : ∃ T, s ∉ T ∧ insert s T = S :=
      ⟨S.erase s, Finset.notMem_erase s S, Finset.insert_erase hs⟩
    let x : G ⧸ K s := (1 : G)
    rw [sum_powerset_insert_map hφ hsT (hE s hs), comp_map_eq_self x
      (by simpa [x] using hK s hs) _ (hφ _) _ fun a ↦ ?_, sub_self]
    -- By exactness, it remains to see that the connecting map kills `D`. This is the induction
    -- hypothesis for the kernel of `k[G/K_s] ⊗ A ⟶ A`, the set `T`, and `I ↦ E_(I \ {s})`.
    refine (ShortComplex.moduleCat_exact_iff _).1
      (mapShortComplex₃_exact (permSES_shortExact A x) rfl) _ ?_
    have hX (I) (hI : s ∉ I) (g) (x : G ⧸ K s) : E I g • x = g • x := by
      induction x using QuotientGroup.induction_on with | _ y
      refine (QuotientGroup.eq.2 ?_).symm
      simpa [mul_assoc] using mul_mem (hN s hs I hI (g * y)) (inv_mem (hN s hs I hI y))
    have hT {i} (hi : i ∈ T) : i ≠ s := fun h ↦ hsT (h ▸ hi)
    have hT' {i} (hi : i ∈ T) : ({i} : Finset ι).erase s = {i} :=
      Finset.erase_eq_of_notMem (by simpa using (hT hi).symm)
    have hD := sum_powerset_map_comp_δ hφ hsT x hX n
    rw [ih T (fun i hi I hiI ↦ ?_) (fun i hi g hg ↦ ?_)
      (fun i hi I hiI ↦ hN i (Finset.mem_insert_of_mem hi) _
        fun h ↦ hiI (Finset.mem_of_mem_erase h))
      (fun I ↦ selfRes_hom_toLinearMap ..)
      (by rw [Finset.card_insert_of_notMem hsT] at hn; omega), comp_zero] at hD
    · exact congr($hD a)
    · rw [Finset.erase_insert_of_ne (hT hi), hT' hi, hE i (Finset.mem_insert_of_mem hi) _
        (fun h ↦ hiI (Finset.mem_of_mem_erase h))]
    · rw [hT' hi]
      exact hK i (Finset.mem_insert_of_mem hi) g hg

end Sum

/-- **`H₁` is additive in the homomorphism.** If a homomorphism `h` is the pointwise product of the
homomorphisms `f` and `g`, then the map it induces on `H₁` with trivial coefficients is the sum of
the maps induced by `f` and `g`. The target need not be commutative. -/
theorem map_trivial_eq_add_of_mul {H : Type u} [Group H] (V : Type u) [AddCommGroup V] [Module k V]
    {f g h : G →* H} (hfg : ∀ x, h x = f x * g x) :
    map h (isIntertwiningMap_trivial (R := k) V h).toRes 1 =
      map f (isIntertwiningMap_trivial (R := k) V f).toRes 1 +
        map g (isIntertwiningMap_trivial (R := k) V g).toRes 1 := by
  ext y
  refine (H1AddEquivOfIsTrivial (Rep.trivial k H V)).injective ?_
  have hab : (Group.Abelianization.map h).toAdditive.toIntLinearMap =
      (Group.Abelianization.map f).toAdditive.toIntLinearMap +
        (Group.Abelianization.map g).toAdditive.toIntLinearMap := by
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    -- on the class of `x`, the two sides are the classes of `h x` and `f x * g x` by definition
    exact congrArg (fun y ↦ Additive.ofMul (Group.Abelianization.of y)) (hfg x)
  rw [ModuleCat.hom_add, LinearMap.add_apply, map_add, H1AddEquivOfIsTrivial_map,
    H1AddEquivOfIsTrivial_map, H1AddEquivOfIsTrivial_map, hab,
    TensorProduct.map_add_left,
    LinearMap.add_apply]
  simp only [Representation.IsIntertwiningMap.toRes_hom_toLinearMap]

end TauCeti.groupHomology
