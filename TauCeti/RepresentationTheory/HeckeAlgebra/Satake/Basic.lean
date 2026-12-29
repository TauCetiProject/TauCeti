/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.RepresentationTheory.HeckeAlgebra.CoefficientChange
public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.SubgroupOf

/-!
# The Satake transform

Let `G = B K` for subgroups `B` and `K` of a group `G`, let `ν : B →* Λ` be a homomorphism to a
commutative monoid which is trivial on `B ∩ K`, and let `δ : B →* A` be a weight with values in a
commutative semiring `A`, also trivial on `B ∩ K`. The **Satake transform** of weight `δ` is the
homomorphism of `A`-algebras

`Subgroup.HeckeFunctionAlgebra.satakeTransform : 𝓗(G, K; A) →ₐ[A] A[Λ]`,
`f ↦ ∑_{b ∈ B / (B ∩ K)} f(b) δ(b) [ν(b)]`.

In the motivating example `G` is the group of points of an unramified reductive group over a
nonarchimedean local field, `K` is a hyperspecial subgroup, `B = T N` is a Borel subgroup, and `ν`
is the projection of `B` to the lattice `Λ = T / (T ∩ K)`, whose kernel is `N (B ∩ K)`. The
transform of weight `1` is the raw transform, whose coefficient at the class of `t` is
`∑_{n ∈ N / (N ∩ K)} f(t n)`, the integral of `f` over `t N`; it needs no square root of the
residue cardinality. The transform of weight `δ_B^{1/2}` is the normalized transform.

The transform is the character by which `𝓗(G, K; A[Λ])` acts on the spherical line of the universal
unramified principal series, coinduced from the character `b ↦ δ(b) [ν(b)]` of `B`. In particular it
is multiplicative because the Hecke algebra acts on that line, and evaluating it at a character `t`
of `Λ` gives the eigenvalue of `f` on the spherical line of the representation coinduced from
`b ↦ δ(b) t(ν(b))`.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.universalCharacter`: the character `b ↦ δ(b) [ν(b)]` of `B`.
* `Subgroup.HeckeFunctionAlgebra.satakeTransform`: the Satake transform, as an algebra homomorphism.

## Main results

* `Subgroup.HeckeFunctionAlgebra.coeff_satakeTransform`: its coefficients are sums over the cosets
  of `N ∩ K` in `N`, where `N (B ∩ K)` is the kernel of `ν`.
* `Representation.coindHeckeCharacter_mapRingHom_algebraMap`: the Hecke eigenvalue on the
  spherical line of an unramified principal series is the evaluation of the Satake transform.
* `Subgroup.HeckeFunctionAlgebra.coeff_satakeTransform_mul_comp`: multiplying the weight by a
  character of `Λ` rescales the coefficients, which compares the raw and the normalized transform.
* `Subgroup.HeckeFunctionAlgebra.satakeTransform_mapRingHom`: the transform commutes with extension
  of scalars.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Automorphic forms, representations and
  `L`-functions (Corvallis 1977), Part 1, §IV.
-/

public section

noncomputable section

open scoped MonoidAlgebra Pointwise

namespace Subgroup.HeckeFunctionAlgebra

variable {G A Λ : Type*} [Group G] [CommSemiring A] [CommMonoid Λ] {B K : Subgroup G}

/-- The universal unramified character `b ↦ δ(b) [ν(b)]` of `B` of weight `δ`, with values in
`A[Λ]`, as a representation of `B` on `A[Λ]` by multiplication. -/
def universalCharacter (ν : B →* Λ) (δ : B →* A) : Representation A[Λ] B A[Λ] :=
  (Algebra.lmul A[Λ] A[Λ] : A[Λ] →* Module.End A[Λ] A[Λ]).comp
    (MonoidAlgebra.singleHom.comp (δ.prod ν))

@[simp]
theorem universalCharacter_apply (ν : B →* Λ) (δ : B →* A) (b : B) (x : A[Λ]) :
    universalCharacter ν δ b x = MonoidAlgebra.single (ν b) (δ b) * x :=
  (rfl)

section Transform

variable (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k)
  (ν : B →* Λ) (hν : ∀ b : B, (b : G) ∈ K → ν b = 1)
  (δ : B →* A) (hδ : ∀ b : B, (b : G) ∈ K → δ b = 1)

include hν hδ in
/-- The universal unramified character is trivial on `B ∩ K`. -/
theorem universalCharacter_eq_one (b : B) (hb : (b : G) ∈ K) :
    universalCharacter ν δ b = 1 :=
  LinearMap.ext fun x ↦ by
    rw [universalCharacter_apply, hν b hb, hδ b hb, ← MonoidAlgebra.one_def, one_mul,
      one_apply_eq_self]

/-- The **Satake transform** of weight `δ : B →* A` along `ν : B →* Λ`, for `G = B K`. It is the
homomorphism of `A`-algebras sending `f` to `∑_{b ∈ B / (B ∩ K)} f(b) δ(b) [ν(b)]`, see
`Subgroup.HeckeFunctionAlgebra.satakeTransform_apply`. The weight `1` gives the raw transform and
the weight `δ_B^{1/2}` gives the normalized transform. -/
def satakeTransform : K.HeckeFunctionAlgebra A →ₐ[A] A[Λ] where
  toRingHom := ((universalCharacter ν δ).coindHeckeCharacter hBK
    (universalCharacter_eq_one ν hν δ hδ) : K.HeckeFunctionAlgebra A[Λ] →+* A[Λ]).comp
      (mapRingHom K (algebraMap A A[Λ]))
  commutes' a := by simp

/-- The Satake transform of `f` is the eigenvalue of `f` on the spherical line of the representation
coinduced from the universal unramified character. -/
theorem satakeTransform_eq_coindHeckeCharacter (f : K.HeckeFunctionAlgebra A) :
    satakeTransform hBK ν hν δ hδ f =
      (universalCharacter ν δ).coindHeckeCharacter hBK (universalCharacter_eq_one ν hν δ hδ)
        (mapRingHom K (algebraMap A A[Λ]) f) :=
  (rfl)

/-- The function `b ↦ f (x b)` on a subgroup `B`, for a Hecke function `f` on `G` and `x : G`, is
supported on finitely many cosets of `B ∩ K`. -/
theorem finite_support_mul_out_subgroupOf (f : K.HeckeFunctionAlgebra A) (x : G) :
    (Function.support fun b : B ⧸ K.subgroupOf B ↦ f (x * (b.out : B))).Finite := by
  have hx : (Function.support fun q : G ⧸ K ↦ f (x * q.out)).Finite := by
    simpa using QuotientGroup.finite_support_comp_inv_mul
      (fun g k hk ↦ f.isHeckeFunction.mul_right g hk) f.isHeckeFunction.finite_support x⁻¹
  refine (hx.preimage (quotientSubgroupOfToQuotient_injective K B).injOn).subset fun b hb ↦ ?_
  rwa [Set.mem_preimage, quotientSubgroupOfToQuotient_eq_mk_out, Function.mem_support,
    QuotientGroup.apply_out_mk (f := fun y ↦ f (x * y)) fun g k hk ↦ by
      rw [← mul_assoc, f.isHeckeFunction.mul_right _ hk]]

/-- The restriction of a Hecke function on `G` to a subgroup `B` is supported on finitely many
cosets of `B ∩ K`. -/
theorem finite_support_out_subgroupOf (f : K.HeckeFunctionAlgebra A) :
    (Function.support fun b : B ⧸ K.subgroupOf B ↦ f (b.out : B)).Finite := by
  simpa using f.finite_support_mul_out_subgroupOf (B := B) 1

/-- The Satake transform as a sum over the cosets of `B ∩ K` in `B`. -/
theorem satakeTransform_apply (f : K.HeckeFunctionAlgebra A) :
    satakeTransform hBK ν hν δ hδ f = ∑ᶠ b : B ⧸ K.subgroupOf B,
      MonoidAlgebra.single (ν b.out) (f (b.out : B) * δ b.out) := by
  rw [satakeTransform_eq_coindHeckeCharacter,
    Representation.coindHeckeCharacter_eq_finsum_quotient_subgroupOf]
  refine finsum_congr fun b ↦ ?_
  rw [universalCharacter_apply, mapRingHom_apply, mul_one, MonoidAlgebra.coe_algebraMap]
  simp [MonoidAlgebra.single_mul_single]

private theorem finite_support_single (f : K.HeckeFunctionAlgebra A) :
    (Function.support fun b : B ⧸ K.subgroupOf B ↦
      (MonoidAlgebra.single (ν b.out) (f (b.out : B) * δ b.out) : A[Λ])).Finite :=
  f.finite_support_out_subgroupOf.subset fun b hb h ↦ hb <| by simp [h]

/-- Evaluating the Satake transform at a character `t` of `Λ` with values in an `A`-algebra gives a
sum over the cosets of `B ∩ K` in `B`. -/
theorem lift_satakeTransform {R : Type*} [CommSemiring R] [Algebra A R] (t : Λ →* R)
    (f : K.HeckeFunctionAlgebra A) :
    MonoidAlgebra.lift A R Λ t (satakeTransform hBK ν hν δ hδ f) =
      ∑ᶠ b : B ⧸ K.subgroupOf B, (f (b.out : B) * δ b.out) • t (ν b.out) := by
  rw [satakeTransform_apply, map_finsum _ (finite_support_single ν δ f)]
  simp only [MonoidAlgebra.lift_single]

/-- The Satake transform of the indicator of `K g K`, when the left cosets of `K` in `K g K` are
represented by elements `b i` of `B`. -/
theorem satakeTransform_indicatorDoubleCoset {g : G} [(ConjAct.toConjAct g • K).IsFiniteRelIndex K]
    {ι : Type*} [Fintype ι] {b : ι → B} (hb : K.IsCosetSystem K g fun i ↦ (b i : G)) :
    satakeTransform hBK ν hν δ hδ (indicatorDoubleCoset K A g) =
      ∑ i, MonoidAlgebra.single (ν (b i)) (δ (b i)) := by
  rw [satakeTransform_eq_coindHeckeCharacter, mapRingHom_indicatorDoubleCoset,
    Representation.coindHeckeCharacter_indicatorDoubleCoset _ _ _ hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_one (b i : G), Representation.coindSphericalEquiv_symm_apply_mul _ hBK _ 1 (b i)
    K.one_mem, universalCharacter_apply, mul_one]

/-- The Satake transform is functorial in `Λ`: restricting along `μ : Λ →* Λ'` replaces `ν` by
`μ ∘ ν`. -/
theorem mapDomainAlgHom_comp_satakeTransform {Λ' : Type*} [CommMonoid Λ'] (μ : Λ →* Λ') :
    (MonoidAlgebra.mapDomainAlgHom A A μ).comp (satakeTransform hBK ν hν δ hδ) =
      satakeTransform hBK (μ.comp ν) (fun b hb ↦ by simp [hν b hb]) δ hδ := by
  ext1 f
  rw [AlgHom.comp_apply, satakeTransform_apply, satakeTransform_apply,
    map_finsum _ (finite_support_single ν δ f)]
  simp

/-- The Satake transform commutes with extension of scalars along `φ : A →+* A'`. -/
theorem satakeTransform_mapRingHom {A' : Type*} [CommSemiring A'] (φ : A →+* A')
    (f : K.HeckeFunctionAlgebra A) :
    satakeTransform hBK ν hν ((φ : A →* A').comp δ) (fun b hb ↦ by simp [hδ b hb])
        (mapRingHom K φ f) =
      MonoidAlgebra.mapRingHom Λ φ (satakeTransform hBK ν hν δ hδ f) := by
  rw [satakeTransform_apply, satakeTransform_apply, map_finsum _ (finite_support_single ν δ f)]
  simp

/-! ### Coefficients -/

/-- The coefficient of the Satake transform at `l` is the sum over the fibre of `ν` above `l`. -/
theorem coeff_satakeTransform_eq_finsum [DecidableEq Λ] (f : K.HeckeFunctionAlgebra A) (l : Λ) :
    (satakeTransform hBK ν hν δ hδ f).coeff l = ∑ᶠ b : B ⧸ K.subgroupOf B,
      if ν b.out = l then f (b.out : B) * δ b.out else 0 := by
  have h := map_finsum ((FunLike.evalAddMonoidHom (Λ →₀ A) l).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom) (finite_support_single ν δ f)
  rw [satakeTransform_apply]
  refine h.trans (finsum_congr fun b ↦ ?_)
  simp [Finsupp.single_apply, eq_comm]

/-- The coefficient of the Satake transform at an element outside the image of `ν` is zero. -/
theorem coeff_satakeTransform_of_notMem_range (f : K.HeckeFunctionAlgebra A) {l : Λ}
    (hl : l ∉ Set.range ν) : (satakeTransform hBK ν hν δ hδ f).coeff l = 0 := by
  classical
  rw [coeff_satakeTransform_eq_finsum]
  exact finsum_eq_zero_of_forall_eq_zero fun b ↦ ite_eq_right fun h ↦ hl ⟨_, h⟩

/-- Multiplying the weight by the pullback of a character `ξ` of `Λ` multiplies the coefficient of
the Satake transform at `l` by `ξ l`. When the weight `δ_B^{1/2}` is pulled back from `Λ`, this
compares the normalized transform with the raw one. -/
theorem coeff_satakeTransform_mul_comp (ξ : Λ →* A) (f : K.HeckeFunctionAlgebra A) (l : Λ) :
    (satakeTransform hBK ν hν (δ * ξ.comp ν) (fun b hb ↦ by simp [hν b hb, hδ b hb]) f).coeff l =
      ξ l * (satakeTransform hBK ν hν δ hδ f).coeff l := by
  classical
  rw [coeff_satakeTransform_eq_finsum, coeff_satakeTransform_eq_finsum, ← smul_eq_mul (ξ l),
    smul_finsum' _ (f.finite_support_out_subgroupOf.subset fun b hb h ↦ hb <| by simp [h])]
  refine finsum_congr fun b ↦ ?_
  split_ifs with h
  · simp only [_root_.mul_apply, MonoidHom.comp_apply, h, smul_eq_mul]
    ring
  · rw [smul_zero]

/-- **The coefficients of the Satake transform.** Let `N ≤ B` be a subgroup on which `ν` and `δ` are
trivial and such that the kernel of `ν` is contained in `N K`. Then the coefficient of the transform
of `f` at `ν b` is `δ b` times the sum of `f (b n)` over the cosets of `N ∩ K` in `N`. -/
theorem coeff_satakeTransform {N : Subgroup G} (hNB : N ≤ B)
    (hνN : ∀ n : N, ν (inclusion hNB n) = 1) (hδN : ∀ n : N, δ (inclusion hNB n) = 1)
    (hker : ∀ b : B, ν b = 1 → ∃ n ∈ N, ∃ k ∈ K, (b : G) = n * k)
    (f : K.HeckeFunctionAlgebra A) (b : B) :
    (satakeTransform hBK ν hν δ hδ f).coeff (ν b) =
      δ b * ∑ᶠ n : N ⧸ K.subgroupOf N, f (b * (n.out : N)) := by
  classical
  let e : N ⧸ K.subgroupOf N → B ⧸ K.subgroupOf B := fun n ↦ (b * inclusion hNB n.out : B)
  have he : Function.Injective e := fun m n h ↦ by
    rw [← QuotientGroup.out_eq' m, ← QuotientGroup.out_eq' n, QuotientGroup.eq, mem_subgroupOf]
    simpa [e, QuotientGroup.eq, mem_subgroupOf, mul_assoc] using h
  let F : B → A := fun x ↦ if ν x = ν b then f x * δ x else 0
  have hF : ∀ x, ∀ k ∈ K.subgroupOf B, F (x * k) = F x := fun x k hk ↦ by
    have hfk : f ((x * k : B) : G) = f x := f.isHeckeFunction.mul_right _ hk
    simp only [F, hfk, map_mul, hν k hk, hδ k hk, mul_one]
  have hFe : ∀ n : N ⧸ K.subgroupOf N, F (e n).out = δ b * f (b * (n.out : N)) := fun n ↦ by
    rw [QuotientGroup.apply_out_mk hF]
    simp [F, hνN, hδN, mul_comm]
  rw [coeff_satakeTransform_eq_finsum, ← smul_eq_mul,
    smul_finsum' _ (f.finite_support_mul_out_subgroupOf b)]
  refine Eq.trans ?_ ((finsum_mem_range (f := fun q ↦ F q.out) he).trans (finsum_congr hFe))
  rw [← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' _ _ _ fun q hq ↦ ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ q⟩
  have hq' : ν q.out = ν b := by_contra fun h ↦ hq (ite_eq_right h)
  obtain ⟨n, hn, k, hk, h⟩ := hker (b⁻¹ * q.out) (by
    rw [map_mul, hq', ← map_mul, inv_mul_cancel, map_one])
  refine ⟨((⟨n, hn⟩ : N) : N ⧸ K.subgroupOf N), ?_⟩
  obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf N) ⟨n, hn⟩
  have hl' : (l : G) ∈ K := l.property
  rw [← QuotientGroup.out_eq' q]
  simp only [e, QuotientGroup.eq, mem_subgroupOf, hl]
  have hq'' : ((q.out : B) : G) = b * (n * k) := by
    rw [← h]
    simp
  simpa [hq'', mul_assoc] using K.mul_mem (K.inv_mem hl') hk

/-- **The Satake transform without unipotent part.** If the kernel of `ν` is `B ∩ K`, as for a
torus `G = B` with maximal compact subgroup `K` and `Λ = G / K`, then the coefficient of the
transform of `f` at `ν b` is `δ b * f b`. -/
theorem coeff_satakeTransform_of_ker_le (hker : ∀ b : B, ν b = 1 → (b : G) ∈ K)
    (f : K.HeckeFunctionAlgebra A) (b : B) :
    (satakeTransform hBK ν hν δ hδ f).coeff (ν b) = δ b * f b := by
  rw [coeff_satakeTransform hBK ν hν δ hδ (N := ⊥) bot_le
    (fun n ↦ by rw [Subsingleton.elim n 1, map_one, map_one])
    (fun n ↦ by rw [Subsingleton.elim n 1, map_one, map_one])
    (fun x hx ↦ ⟨1, one_mem _, x, hker x hx, (one_mul _).symm⟩)]
  have : Unique ((⊥ : Subgroup G) ⧸ K.subgroupOf ⊥) := Quotient.instUniqueQuotient _
  rw [finsum_unique, Subsingleton.elim (Quotient.out _) (1 : (⊥ : Subgroup G)),
    OneMemClass.coe_one, mul_one]

end Transform

end Subgroup.HeckeFunctionAlgebra

namespace Representation

open Subgroup.HeckeFunctionAlgebra

variable {G A Λ : Type*} [Group G] [CommSemiring A] [CommMonoid Λ] {B K : Subgroup G}

/-- **The Hecke eigenvalue of an unramified principal series is a value of the Satake transform.**
Let `R` be a commutative `A`-algebra and suppose `B` acts through `σ` on `R` by `b ↦ δ(b) t(ν(b))`
for a character `t : Λ →* R`. Then a Hecke function `f` with values in `A` acts on the spherical
line of the representation coinduced from `σ` by the value at `t` of its Satake transform of weight
`δ`. -/
theorem coindHeckeCharacter_mapRingHom_algebraMap {R : Type*} [CommSemiring R] [Algebra A R]
    (σ : Representation R B R)
    (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k) (hσ : ∀ b : B, (b : G) ∈ K → σ b = 1)
    (ν : B →* Λ) (hν : ∀ b : B, (b : G) ∈ K → ν b = 1)
    (δ : B →* A) (hδ : ∀ b : B, (b : G) ∈ K → δ b = 1)
    (t : Λ →* R) (hσt : ∀ b : B, σ b 1 = δ b • t (ν b)) (f : K.HeckeFunctionAlgebra A) :
    σ.coindHeckeCharacter hBK hσ (mapRingHom K (algebraMap A R) f) =
      MonoidAlgebra.lift A R Λ t (satakeTransform hBK ν hν δ hδ f) := by
  rw [lift_satakeTransform, coindHeckeCharacter_eq_finsum_quotient_subgroupOf]
  simp only [mapRingHom_apply, hσt, mul_smul, ← Algebra.smul_def]

/-- The Hecke character on the spherical line of an unramified principal series, with the same
coefficients for the Hecke algebra and the representation, is the Satake transform followed by
evaluation at the parameter `t`. -/
theorem coindHeckeCharacter_eq_lift_comp_satakeTransform (σ : Representation A B A)
    (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k) (hσ : ∀ b : B, (b : G) ∈ K → σ b = 1)
    (ν : B →* Λ) (hν : ∀ b : B, (b : G) ∈ K → ν b = 1)
    (δ : B →* A) (hδ : ∀ b : B, (b : G) ∈ K → δ b = 1)
    (t : Λ →* A) (hσt : ∀ b : B, σ b 1 = δ b * t (ν b)) :
    σ.coindHeckeCharacter hBK hσ =
      (MonoidAlgebra.lift A A Λ t).comp (satakeTransform hBK ν hν δ hδ) := by
  ext1 f
  simpa using σ.coindHeckeCharacter_mapRingHom_algebraMap hBK hσ ν hν δ hδ t hσt f

end Representation
