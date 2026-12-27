/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.ConfigurationComplex
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Permutation
import TauCeti.RepresentationTheory.Homological.GroupHomology.InnerConjugation

/-!
# Homogeneous tuples as chains of a group, and Shapiro's isomorphism on chains

Mathlib computes the homology of a group `G` from the complex of inhomogeneous chains, in which
products of the entries of a tuple appear in the differential. Explicit cycles are easier to
handle in homogeneous form, where the differential deletes the entries of a tuple one after the
other. For a representation `A` of `G`, a tuple `(g₀, …, gₙ)` of elements of `G` and `a : A`, this
file defines

`homogeneousChain A g a = (g₀ • a) · [g₀ g₁⁻¹ | … | gₙ₋₁ gₙ⁻¹]`.

It is the chain of `(g₀, …, gₙ) ⊗ a` in the tensor product over `G` of the homogeneous bar
resolution, with `G` acting on tuples by simultaneous multiplication on the right, and `A`:

* `(g₀ h, …, gₙ h) ⊗ a = (g₀, …, gₙ) ⊗ h a`;
* the differential is `∑ᵢ (-1)ⁱ (g₀, …, ĝᵢ, …, gₙ) ⊗ a`.

The second half of the file makes Shapiro's isomorphism `Hₙ(G, k[X]) ≅ Hₙ(Stab x, k)`, for a
transitive action of `G` on `X`, explicit on chains. Let `π : Stab x →* K` be a homomorphism and
`p : G → K` a map with `p (g h) = p g * π h` for `h` in the stabilizer. Then

`(g₀, …, gₙ) ⊗ [x] ↦ (p g₀, …, p gₙ)`

is a chain map to the chains of `K`, and it induces Shapiro's isomorphism followed by `π_*`. For
`π` the identity, such a `p` is `g ↦ s(g • x)⁻¹ g`, for a choice `s(y)` of elements carrying `x`
to `y`.

## Main definitions

* `TauCeti.groupHomology.homogeneousChain`: the chain of a homogeneous tuple.
* `TauCeti.groupHomology.shapiroChainsMap`: the chain map `C_*(G, k[X]) ⟶ C_*(K, k)` of a map `p`.

## Main results

* `Fin.partialProd_mul_inv`: the telescoping product behind the homogeneous form.
* `TauCeti.groupHomology.homogeneousChain_mul_right`,
  `TauCeti.groupHomology.d_homogeneousChain`: the two rules above.
* `TauCeti.groupHomology.chainsMap_f_homogeneousChain`: the map on chains induced by a
  homomorphism and a morphism of representations, on a homogeneous tuple, and
  `TauCeti.groupHomology.chainsMap_configurationDifferential_homogeneousChain`: the case of the
  differential of the complex of ordered configurations.
* `TauCeti.groupHomology.chainsIso₂_hom_homogeneousChain`, `TauCeti.groupHomology.π_eq_H2π`: the
  passage to Mathlib's model of `H₂` by `2`-cycles on `G × G`.
* `TauCeti.groupHomology.shapiroChainsMap_f_homogeneousChain`: the values of the chain map.
* `TauCeti.groupHomology.homologyMap_shapiroChainsMap`: it induces Shapiro's isomorphism followed
  by the map induced by `π`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Section I.5 (the bar resolution), Section III.1 (chains) and Section III.6 (Shapiro's lemma).
-/

public section

noncomputable section

open CategoryTheory Finsupp MulAction

universe u

/-- The partial products of the quotients `gᵢ * gᵢ₊₁⁻¹` of successive entries of a tuple
telescope. -/
theorem Fin.partialProd_mul_inv {G : Type*} [Group G] {n : ℕ} (g : Fin (n + 1) → G)
    (i : Fin (n + 1)) :
    Fin.partialProd (fun j : Fin n ↦ g j.castSucc * (g j.succ)⁻¹) i = g 0 * (g i)⁻¹ := by
  have h := congrFun (Fin.partialProd_left_inv fun j ↦ (g j)⁻¹) i
  simp only [Pi.smul_apply, smul_eq_mul, inv_inv] at h
  rw [← h, mul_inv_cancel_left]

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

section Homogeneous

variable (A : Rep.{u} k G) {n : ℕ}

/-- The inhomogeneous chain attached to a homogeneous tuple `(g₀, …, gₙ)` and a coefficient `a`:
the tuple `[g₀ g₁⁻¹ | … | gₙ₋₁ gₙ⁻¹]` with coefficient `g₀ • a`. Homogeneous tuples are considered
up to simultaneous multiplication on the right, see
`TauCeti.groupHomology.homogeneousChain_mul_right`. -/
def homogeneousChain (g : Fin (n + 1) → G) : A →ₗ[k] (Fin n → G) →₀ A :=
  lsingle (fun i ↦ g i.castSucc * (g i.succ)⁻¹) ∘ₗ A.ρ (g 0)

variable {A}

theorem homogeneousChain_apply (g : Fin (n + 1) → G) (a : A) :
    homogeneousChain A g a = single (fun i ↦ g i.castSucc * (g i.succ)⁻¹) (A.ρ (g 0) a) :=
  (rfl)

/-- A common factor on the right of a homogeneous tuple moves to the coefficient. -/
theorem homogeneousChain_mul_right (g : Fin (n + 1) → G) (h : G) (a : A) :
    homogeneousChain A (fun i ↦ g i * h) a = homogeneousChain A g (A.ρ h a) := by
  simp [homogeneousChain_apply, mul_assoc]

/-- Every inhomogeneous tuple `[g₁ | … | gₙ]` comes from a homogeneous one, namely from
`(1, g₁⁻¹, (g₁ g₂)⁻¹, …)`. -/
theorem homogeneousChain_inv_partialProd (g : Fin n → G) (a : A) :
    homogeneousChain A (fun i ↦ (Fin.partialProd g i)⁻¹) a = single g a := by
  simp [homogeneousChain_apply, Fin.partialProd_right_inv]

/-- **The differential of a homogeneous tuple** deletes its entries, with alternating signs. -/
theorem d_homogeneousChain (g : Fin (n + 2) → G) (a : A) :
    (inhomogeneousChains A).d (n + 1) n (homogeneousChain A g a) =
      ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • homogeneousChain A (g ∘ i.succAbove) a := by
  rw [inhomogeneousChains.d_def, homogeneousChain_apply, inhomogeneousChains.d_single]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (Fin.sum_univ_succ _).symm
  · simp [homogeneousChain_apply, Function.comp_def]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.val_succ, homogeneousChain_apply]
    congr 2
    funext i
    rw [← Fin.inv_partialProd_mul_eq_contractNth, Fin.partialProd_mul_inv,
      Fin.partialProd_mul_inv, ← Fin.succ_succAbove_succ]
    simp [mul_assoc]

/-- The differential of a homogeneous pair. -/
theorem d_homogeneousChain_pair (g h : G) (a : A) :
    (inhomogeneousChains A).d 1 0 (homogeneousChain A ![g, h] a) =
      homogeneousChain A ![h] a - homogeneousChain A ![g] a := by
  have h₀ : ![g, h] ∘ Fin.succ = ![h] := by ext i; fin_cases i; rfl
  have h₁ : ![g, h] ∘ Fin.succAbove 1 = ![g] := by ext i; fin_cases i; rfl
  refine (d_homogeneousChain _ a).trans ?_
  simp [Fin.sum_univ_two, h₀, h₁, sub_eq_add_neg]

/-- The differential of a homogeneous triple. -/
theorem d_homogeneousChain_triple (g h j : G) (a : A) :
    (inhomogeneousChains A).d 2 1 (homogeneousChain A ![g, h, j] a) =
      homogeneousChain A ![h, j] a - homogeneousChain A ![g, j] a +
        homogeneousChain A ![g, h] a := by
  have h₀ : ![g, h, j] ∘ Fin.succ = ![h, j] := by ext i; fin_cases i <;> rfl
  have h₁ : ![g, h, j] ∘ Fin.succAbove 1 = ![g, j] := by ext i; fin_cases i <;> rfl
  have h₂ : ![g, h, j] ∘ Fin.succAbove 2 = ![g, h] := by ext i; fin_cases i <;> rfl
  refine (d_homogeneousChain _ a).trans ?_
  simp [Fin.sum_univ_three, h₀, h₁, h₂, sub_eq_add_neg]

/-- The map on chains induced by a homomorphism `f` and a morphism `φ` of representations applies
`f` to the entries of a homogeneous tuple and `φ` to its coefficient. -/
@[simp]
theorem chainsMap_f_homogeneousChain {B : Rep.{u} k H} (f : G →* H) (φ : A ⟶ Rep.res f B)
    (g : Fin (n + 1) → G) (a : A) :
    (chainsMap f φ).f n (homogeneousChain A g a) = homogeneousChain B (f ∘ g) (φ.hom a) := by
  rw [homogeneousChain_apply, chainsMap_f_single, homogeneousChain_apply]
  congr 1
  · funext i
    simp
  · exact Rep.hom_comm_apply φ (g 0) a

/-- With coefficients in a permutation representation, an element moving the point `x` can be moved
to the entries of a homogeneous tuple. -/
theorem homogeneousChain_single_smul {X : Type u} [MulAction G X] (g : Fin (n + 1) → G) (h : G)
    (x : X) (r : k) :
    homogeneousChain (Rep.ofMulAction k G X) g (MonoidAlgebra.single (h • x) r) =
      homogeneousChain (Rep.ofMulAction k G X) (fun i ↦ g i * h) (MonoidAlgebra.single x r) := by
  rw [homogeneousChain_mul_right]
  simp

/-- The case of a homogeneous pair of `TauCeti.groupHomology.homogeneousChain_single_smul`. -/
theorem homogeneousChain_pair_single_smul {X : Type u} [MulAction G X] (g h s : G) (x : X)
    (r : k) :
    homogeneousChain (Rep.ofMulAction k G X) ![g, h] (MonoidAlgebra.single (s • x) r) =
      homogeneousChain (Rep.ofMulAction k G X) ![g * s, h * s] (MonoidAlgebra.single x r) := by
  rw [homogeneousChain_single_smul]
  congr 2
  ext i : 1
  fin_cases i <;> rfl

/-- The map on chains induced by the differential of the complex of ordered configurations sends
`(g₀, …, gₙ) ⊗ [x]` to the alternating sum of the chains `(g₀, …, gₙ) ⊗ [∂ᵢ x]`. -/
theorem chainsMap_configurationDifferential_homogeneousChain {X : Type u} [MulAction G X] {m : ℕ}
    (g : Fin (n + 1) → G) (x : Fin (m + 1) ↪ X) (r : k) :
    (chainsMap (MonoidHom.id G) (configurationDifferential k G X m)).f n
        (homogeneousChain (Rep.ofMulAction k G _) g (MonoidAlgebra.single x r)) =
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) •
        homogeneousChain (Rep.ofMulAction k G _) g
          (MonoidAlgebra.single (configurationFace G X i x) r) := by
  refine (chainsMap_f_homogeneousChain _ _ _ _).trans ?_
  rw [configurationDifferential_single, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_zsmul _ _ _

end Homogeneous

section DegreeTwo

variable {A : Rep.{u} k G}

/-- The chain of a homogeneous triple in Mathlib's model `G × G →₀ A` of the `2`-chains. -/
theorem chainsIso₂_hom_homogeneousChain (g : Fin 3 → G) (a : A) :
    (chainsIso₂ A).hom (homogeneousChain A g a) =
      single (g 0 * (g 1)⁻¹, g 1 * (g 2)⁻¹) (A.ρ (g 0) a) := by
  rw [homogeneousChain_apply]
  exact Finsupp.domLCongr_single _ _ _

/-- The class of a cycle of the complex of inhomogeneous chains is the class of every `2`-cycle
on `G × G` which differs from it by a boundary. -/
theorem π_eq_H2π (z : cycles A 2) (x : cycles₂ A) (w : G × G × G →₀ A)
    (h : (chainsIso₂ A).hom (iCycles A 2 z) = (x : G × G →₀ A) + d₃₂ A w) :
    π A 2 z = H2π A x := by
  have h₁ : ((isoCycles₂ A).hom z : G × G →₀ A) = (chainsIso₂ A).hom (iCycles A 2 z) :=
    isoCycles₂_hom_comp_i_apply A z
  have h₂ : π A 2 z = H2π A ((isoCycles₂ A).hom z) := by simp [H2π]
  rw [h₂, H2π_eq_iff, h₁, h, add_sub_cancel_left]
  exact ⟨w, rfl⟩

end DegreeTwo

section Shapiro

variable {K X : Type u} [Group K] [MulAction G X] [IsPretransitive G X] {n : ℕ}

/-- For a transitive action of `G` on `X` and a point `x`, a linear map out of the chains of `G`
with coefficients in `k[X]` is determined by its values on the chains `(g₀, …, gₙ) ⊗ [x]`. -/
theorem linearMap_ext_homogeneousChain_single {M : Type*} [AddCommMonoid M] [Module k M] (x : X)
    {f f' : ((Fin n → G) →₀ Rep.ofMulAction k G X) →ₗ[k] M}
    (h : ∀ (g : Fin (n + 1) → G) (r : k),
      f (homogeneousChain (Rep.ofMulAction k G X) g (MonoidAlgebra.single x r)) =
        f' (homogeneousChain (Rep.ofMulAction k G X) g (MonoidAlgebra.single x r))) :
    f = f' := by
  refine Finsupp.lhom_ext fun g a ↦ ?_
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [single_add, map_add, map_add, ha, hb]
  | single y r =>
    obtain ⟨s, rfl⟩ := exists_smul_eq G x y
    rw [← homogeneousChain_inv_partialProd (A := Rep.ofMulAction k G X),
      homogeneousChain_single_smul]
    exact h _ r

variable (k) in
/-- The value of the chain map `TauCeti.groupHomology.shapiroChainsMap` in one degree. -/
private def shapiroChainsAux (x : X) (p : G → K) (n : ℕ) :
    ((Fin n → G) →₀ MonoidAlgebra k X) →ₗ[k] (Fin n → K) →₀ k :=
  lsum k fun g ↦ Finsupp.lsum k (fun y : X ↦ homogeneousChain (Rep.trivial k K k)
    fun i ↦ p ((Fin.partialProd g i)⁻¹ * (exists_smul_eq G x y).choose)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem shapiroChainsAux_homogeneousChain {x : X} {π : stabilizer G x →* K} {p : G → K}
    (hp : ∀ (g : G) (h : stabilizer G x), p (g * h) = p g * π h) (g : Fin (n + 1) → G) (r : k) :
    shapiroChainsAux k x p n
        (homogeneousChain (Rep.ofMulAction k G X) g (MonoidAlgebra.single x r)) =
      homogeneousChain (Rep.trivial k K k) (p ∘ g) r := by
  -- The element chosen for `P⁻¹ g₀ • x` differs from `P⁻¹ g₀` by an element of the stabilizer.
  have hs := (exists_smul_eq G x (g 0 • x)).choose_spec
  set s := (exists_smul_eq G x (g 0 • x)).choose with hs'
  have hmem : (g 0)⁻¹ * s ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, hs, inv_smul_smul]
  have h := homogeneousChain_mul_right (A := Rep.trivial k K k) (p ∘ g) (π ⟨_, hmem⟩) r
  simp only [Function.comp_apply, ← hp] at h
  rw [homogeneousChain_apply]
  simpa [shapiroChainsAux, Fin.partialProd_mul_inv, ← hs', mul_assoc] using h

/-- **Shapiro's isomorphism on chains.** Let `G` act transitively on `X`, let `x : X`, and let
`p : G → K` satisfy `p (g h) = p g * π h` for a homomorphism `π : Stab x →* K`. This is the chain
map from the chains of `G` with coefficients in `k[X]` to the chains of `K` with coefficients in
`k` which sends `(g₀, …, gₙ) ⊗ [x]` to `(p g₀, …, p gₙ)`, see
`TauCeti.groupHomology.shapiroChainsMap_f_homogeneousChain`. -/
def shapiroChainsMap {x : X} (π : stabilizer G x →* K) (p : G → K)
    (hp : ∀ (g : G) (h : stabilizer G x), p (g * h) = p g * π h) :
    inhomogeneousChains (Rep.ofMulAction k G X) ⟶ inhomogeneousChains (Rep.trivial k K k) where
  f n := ModuleCat.ofHom (shapiroChainsAux k x p n)
  comm' := by
    rintro _ n rfl
    refine ModuleCat.hom_ext (linearMap_ext_homogeneousChain_single x fun g r ↦ ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, shapiroChainsAux_homogeneousChain hp]
    refine (d_homogeneousChain _ _).trans
      (.trans ?_ (congrArg (shapiroChainsAux k x p n) (d_homogeneousChain _ _)).symm)
    simp only [map_sum, map_smul, shapiroChainsAux_homogeneousChain hp, Function.comp_assoc]

variable {x : X} (π : stabilizer G x →* K) (p : G → K)
  (hp : ∀ (g : G) (h : stabilizer G x), p (g * h) = p g * π h)

/-- The chain map `TauCeti.groupHomology.shapiroChainsMap` applies `p` to the entries of a
homogeneous tuple. -/
@[simp]
theorem shapiroChainsMap_f_homogeneousChain (g : Fin (n + 1) → G) (r : k) :
    (shapiroChainsMap π p hp).f n
        (homogeneousChain (Rep.ofMulAction k G X) g (MonoidAlgebra.single x r)) =
      homogeneousChain (Rep.trivial k K k) (p ∘ g) r :=
  shapiroChainsAux_homogeneousChain hp g r

/-- On the chains of the stabilizer of `x`, the chain map `TauCeti.groupHomology.shapiroChainsMap`
is the one induced by the conjugate `h ↦ p 1 * π h * (p 1)⁻¹` of `π`. -/
theorem chainsMap_stabilizerSingleHom_comp_shapiroChainsMap :
    chainsMap (stabilizer G x).subtype (stabilizerSingleHom k G x) ≫ shapiroChainsMap π p hp =
      chainsMap ((MulAut.conj (p 1)).toMonoidHom.comp π)
        (Rep.isIntertwiningMap_trivial k _).toRes := by
  have hp' (h : stabilizer G x) : p (h : G)⁻¹ = p 1 * (π h)⁻¹ := by simpa using hp 1 h⁻¹
  ext n : 1
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun g r ↦ ?_)
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← homogeneousChain_inv_partialProd, chainsMap_f_homogeneousChain,
    chainsMap_f_homogeneousChain, stabilizerSingleHom_hom_apply,
    shapiroChainsMap_f_homogeneousChain, homogeneousChain_apply, homogeneousChain_apply]
  congr 1
  · funext i
    simp [hp', mul_assoc]
  · exact ((Rep.isIntertwiningMap_trivial k _).toRes_hom_apply r).symm

/-- **The chain map `TauCeti.groupHomology.shapiroChainsMap` induces Shapiro's isomorphism**
`Hₙ(G, k[X]) ≅ Hₙ(Stab x, k)` followed by the map induced by `π`. -/
theorem homologyMap_shapiroChainsMap (n : ℕ) :
    HomologicalComplex.homologyMap (shapiroChainsMap π p hp) n =
      (ofMulActionStabilizerIso x n).hom ≫
        _root_.groupHomology.map π (Rep.isIntertwiningMap_trivial k π).toRes n := by
  rw [← Iso.inv_comp_eq, ofMulActionStabilizerIso_inv, _root_.groupHomology.map,
    ← HomologicalComplex.homologyMap_comp, chainsMap_stabilizerSingleHom_comp_shapiroChainsMap]
  exact map_eq_of_conj (p 1) _ _ (fun h ↦ by simp [mul_assoc]) (by ext; simp) n

end Shapiro

end TauCeti.groupHomology
