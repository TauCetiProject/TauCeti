/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.Algebraize
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.ArtinRees
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.TensorProduct.Finite

/-!
# The local criterion for flatness

Let `R` be a Noetherian ring, `S` a Noetherian `R`-algebra, `M` a finite `S`-module and `I` an
ideal of `R` whose extension `I S` lies in the Jacobson radical of `S`. If `I ⊗[R] M → M` is
injective, that is `Tor₁ᴿ(R ⧸ I, M) = 0`, and `M ⧸ I M` is flat over `R ⧸ I`, then `M` is flat
over `R` (`Module.Flat.of_subtype_rTensor_injective`). This is the local criterion for flatness
(Stacks, Tag 00ML), stated with the Jacobson radical in place of a local homomorphism of local
rings. For a local homomorphism `R → S` and `I` the maximal ideal of `R`, the quotient `M ⧸ I M`
is a vector space over the residue field, so flatness of `M` reduces to the vanishing of
`Tor₁ᴿ(κ, M)`. In its infinitesimal form the criterion needs no `Tor₁` hypothesis: `M` is flat
over `R` as soon as `M ⧸ Iⁿ M` is flat over `R ⧸ Iⁿ` for every `n`
(`Module.Flat.of_forall_flat_quotient_pow`), and conversely these quotients are flat when `M` is
(`Module.Flat.quotient_smul_top`). This form applies when `M` is only known modulo powers of `I`,
as for the completion of a ring that is flat over `R` but not yet known to be Noetherian.

The infinitesimal form holds without any Noetherian or finiteness hypothesis, provided that for
every finitely generated ideal `J` of `R` the `I`-adic topology of `R` induces the `I`-adic
topology of `J` (for every `n` there is `m` with `J ⊓ I ^ m ≤ I ^ n J`) and `J ⊗[R] M` is
`I`-adically separated (`Module.Flat.of_forall_flat_quotient_pow_of_isHausdorff`). Over Noetherian
rings these are the Artin–Rees lemma and Krull's intersection theorem. Bosch and Lütkebohmert
reduce their flatness criterion for algebras topologically of finite presentation over a complete
valuation ring of rank one, which need not be Noetherian, to this form. Faithful flatness then
follows from faithful flatness of `M ⧸ I M` over `R ⧸ I` when `I` lies in the Jacobson radical
(`Module.FaithfullyFlat.of_faithfullyFlat_quotient_smul_top`, in
`TauCeti.RingTheory.Flat.Jacobson`).

The closed-fibre injection criterion applies over any local ring: a map from a finite module to
an arbitrary flat module is injective with flat cokernel if its residue-field tensor is injective
(`LinearMap.injective_of_lTensor_residueField_injective` and
`LinearMap.flat_quotient_range_of_lTensor_residueField_injective`). This removes the Noetherian
hypothesis in the identity-map case of the Stacks Project, Algebra §10.99,
Lemma 10.99.1 (Tag 00ME). Lemma 10.128.4 (Tag 046Y) treats the non-Noetherian case with
finite presentation hypotheses. Unlike
`IsLocalRing.split_injective_iff_lTensor_residueField_injective`, this criterion does not require
the target to be finite free or assert that the injection splits. Over an arbitrary commutative
ring, the same conclusions hold if the map is injective on the fibres at all maximal ideals
(`LinearMap.injective_of_forall_lTensor_residueField_injective` and
`LinearMap.flat_quotient_range_of_forall_lTensor_residueField_injective`), since both can be
checked after localizing at the maximal ideals.

Over a Noetherian ring a family of maps out of a flat module can be tested on fibres without any
finiteness of the modules (`Module.Flat.eq_zero_of_forall_lTensor_eq_zero`). If the maps
`u_j : M → N_j` between flat modules are jointly injective after tensoring with the residue field of
every prime ideal, then they are jointly injective after tensoring with every module.

Two special cases of the local criterion for flatness are derived.

* **A regular element** (Stacks, Tag 00ML, for the ideal `(x)`). If `x ∈ R` is `M`-regular, then
  `Tor₁ᴿ(R ⧸ (x), M) = 0` (`IsSMulRegular.span_singleton_subtype_rTensor_injective`), so `M` is
  flat over `R` as soon as `M ⧸ x M` is flat over `R ⧸ (x)` (`Module.Flat.of_flat_quotSMulTop`).
  Conversely `M ⧸ x M` is flat over `R ⧸ (x)` whenever `M` is flat over `R`, so for an
  `M`-regular `x` the two conditions are equivalent (`Module.flat_quotSMulTop_iff_flat`), the flat
  counterpart of Mathlib's `Module.free_quotSMulTop_iff_free`. This is the inductive step of
  miracle flatness (Stacks, Tag 00R4).
* **Flatness over the fibres** (Stacks, Tag 00MP). Let `R → S → T` be ring maps with `S` and `T`
  Noetherian, `M` a finite `T`-module flat over `R`, and `J` an ideal of `R` with `J T` in the
  Jacobson radical of `T`. Flatness over `R` already gives `Tor₁ˢ(S ⧸ J S, M) = 0`
  (`Ideal.map_subtype_rTensor_injective_of_flat`, in `TauCeti.RingTheory.Ideal.TensorProduct`), so
  `M` is flat over `S` as soon as `M ⧸ J M` is flat over `S ⧸ J S`
  (`Module.Flat.of_flat_quotient_map`). For local rings and `J` the maximal ideal of `R`, the
  fibre condition holds automatically when `J S` is the maximal ideal of `S`; in ring
  homomorphism form, `f : S → T` is flat as soon as `f ∘ g` is, for some `g : R → S` with
  `𝔪_R S = 𝔪_S` (`RingHom.Flat.of_comp_of_map_maximalIdeal_eq`). The typical `g` is the map to
  the completion of a Noetherian local ring, which transports flatness of an endomorphism such as
  Frobenius to the completion.

Iterating the criterion along a sequence gives a flatness test for a local homomorphism `R → S`
of Noetherian local rings: if `r₁, …, rₙ` generate the maximal ideal of `R` and their images form
a weakly `S`-regular sequence, then `S` is flat over `R`
(`Module.Flat.of_isWeaklyRegular_map_algebraMap`). Dividing by `r₁` on both sides preserves the
hypotheses, and for `n = 0` the ring `R` is a field. The test needs no regularity of `R` or
Cohen–Macaulayness of `S`; these are only ways of producing the regular sequence. For instance,
the Frobenius endomorphism of a regular local ring of characteristic `p` sends a regular system
of parameters to their `p`-th powers, again a regular sequence, which proves Kunz's theorem
(`TauCeti.IsRegularLocalRing.flat_frobenius`). The ring homomorphism form
`RingHom.Flat.of_isWeaklyRegular_map` applies to such endomorphisms without an algebra
structure of a ring over itself.

A related criterion runs along a regular element of the algebra rather than of the base
(compare Matsumura, Commutative Ring Theory, §22, for local homomorphisms of Noetherian local
rings). If `S` is Noetherian, `M` is a finite `S`-module, `x ∈ S` lies in the Jacobson radical of
`S` and is `M`-regular, and `M ⧸ x M` is flat over `R`, then `M` is flat over `R`
(`Module.Flat.of_flat_quotSMulTop_of_isSMulRegular`). No Noetherian hypothesis on `R` is needed:
the kernel of `M ⊗[R] I → M ⊗[R] R` is a finite `S`-module equal to `x` times itself, so it
vanishes by Nakayama's lemma.

## Implementation notes

By Mathlib's ideal criterion it suffices that `J ⊗[R] M → M` is injective for every ideal `J`.

Steps 1–3 hold without Noetherian hypotheses and live in `TauCeti.RingTheory.Flat.TensorProduct`.

1. Tensoring with `M` preserves injectivity of maps between modules killed by `I`: over `R ⧸ I`
   this is flatness of `M ⧸ I M` (`Ideal.rTensor_injective_of_isTorsionBySet`).
2. If `L ⧸ N` is killed by `I`, then `N ⊗[R] M → L ⊗[R] M` is injective, by a chase along a free
   module covering `L` (`Ideal.subtype_rTensor_injective_of_smul_top_le`).
3. By induction, the same holds when `L ⧸ N` is killed by `Iⁿ`
   (`Ideal.subtype_rTensor_injective_of_pow_smul_top_le`). Applied to `J ⧸ (J ⊓ Iⁿ)` inside
   `R ⧸ Iⁿ`, it shows that the kernel of `J ⊗[R] M → M` comes from `(J ⊓ Iⁿ) ⊗[R] M`
   (`Ideal.mem_range_rTensor_inclusion_inf_pow`).
4. If `J ⊓ I ^ m ⊆ I ^ n J`, an element `t` of the kernel coming from `(J ⊓ I ^ m) ⊗[R] M` lies
   in `I ^ n (J ⊗[R] M)`. When this holds for every `n` and `J ⊗[R] M` is `I`-adically separated,
   `t = 0`. In the Noetherian case the inclusion is the Artin–Rees lemma
   `J ⊓ I ^ (n + c) ⊆ I ^ n J`, and separatedness holds because the image of `J ⊗[R] M` in
   `M ⊗[R] J`, a finite `S`-module (`Module.Finite.tensor`), satisfies Krull's intersection
   theorem over `S`.

For the infinitesimal form, step 3 is replaced by flatness of `M ⧸ Iⁿ M` over `R ⧸ Iⁿ`
(`Ideal.mem_range_rTensor_inclusion_inf_of_flat`), and step 4 is unchanged.

## Main results

* `LinearMap.free_of_lTensor_residueField_injective`,
  `LinearMap.injective_of_lTensor_residueField_injective`, and
  `LinearMap.flat_quotient_range_of_lTensor_residueField_injective`: over a local ring, a map from
  a finite module to a flat module that is injective on the closed fibre has free source, is
  injective, and has flat cokernel.
* `LinearMap.mem_smul_top_of_lTensor_residueField_injective_of_apply_mem_smul_top`: such a map
  reflects membership in the ideal multiple of the module for every ideal.
* `LinearMap.injective_of_forall_lTensor_residueField_injective` and
  `LinearMap.flat_quotient_range_of_forall_lTensor_residueField_injective`: over any commutative
  ring, a map from a finite module to a flat module that is injective on the fibres at all maximal
  ideals is injective and has flat cokernel.
* `Module.Flat.eq_zero_of_forall_lTensor_eq_zero`: over a Noetherian ring, a family of maps between
  flat modules that is jointly injective on the fibres at all primes is jointly injective after
  tensoring with every module.

* `Module.Flat.quotient_of_lTensor_injective`: test quotient flatness on modules killed by the
  ideal.
* `Module.Flat.quotient_span_singleton_pow_smul_top`: for an `M`-regular element `x`, flatness of
  `M ⧸ x M` over `R ⧸ (x)` gives flatness of `M ⧸ xⁿ M` over `R ⧸ (xⁿ)`.
* `Module.Flat.of_lTensor_injective`: the local criterion with a tensor test for quotient flatness.
* `Module.Flat.of_subtype_rTensor_injective`: the local criterion for flatness.
* `Module.Flat.of_forall_flat_quotient_pow_of_isHausdorff`: the infinitesimal form of the local
  criterion without Noetherian hypotheses;
  `Module.flat_iff_forall_flat_quotient_pow_of_isHausdorff` is the equivalence.
* `Module.Flat.of_forall_flat_quotient_pow`: the infinitesimal form of the local criterion over
  Noetherian rings; `Module.flat_iff_forall_flat_quotient_pow` is the equivalence.
* `Module.Flat.quotient_smul_top`: `M ⧸ I M` is flat over `R ⧸ I` when `M` is flat over `R`.
* `Module.Flat.of_flat_quotient_map`: the criterion for flatness over the fibres.
* `Module.Free.of_free_closed_fiber`: for a local map `A → B` of local rings with `B` Noetherian,
  a finite `B`-module `N` flat over `A` is free over `B` if `N ⧸ 𝔪_A N` is free over `B ⧸ 𝔪_A B`.
  This lets one check freeness on the closed fibre in deformation arguments.
* `RingHom.Flat.of_comp_of_map_maximalIdeal_eq`: `f` is flat if `f ∘ g` is flat and `g` maps the
  maximal ideal onto the maximal ideal.
* `Module.Flat.of_flat_quotSMulTop`: the criterion along a regular element.
* `Module.Flat.quotSMulTop`: `M ⧸ x M` is flat over `R ⧸ (x)` when `M` is flat over `R`.
* `Module.flat_quotSMulTop_iff_flat`: for an `M`-regular `x` as above, `M ⧸ x M` is flat over
  `R ⧸ (x)` if and only if `M` is flat over `R`.
* `Module.Flat.of_flat_quotSMulTop_of_isSMulRegular`: the criterion along a regular element of the
  algebra `S`.
* `Module.Flat.of_isWeaklyRegular_map_algebraMap`: a local homomorphism `R → S` of Noetherian
  local rings is flat if generators of the maximal ideal of `R` map to a weakly `S`-regular
  sequence; `RingHom.Flat.of_isWeaklyRegular_map` is the same for a ring homomorphism.

## References

* The Stacks Project, Algebra §10.99, [Tag 00ME](https://stacks.math.columbia.edu/tag/00ME):
  closed-fibre injectivity for local homomorphisms with Noetherian target. The identity-map
  case is extended here to arbitrary local rings. See also
  [Tag 046Y](https://stacks.math.columbia.edu/tag/046Y) for the finitely presented variant.
* [The Stacks Project, Tag 00MK](https://stacks.math.columbia.edu/tag/00MK), the local criterion
  for flatness, and Tag 00ML, its variant for an arbitrary proper ideal.
* [The Stacks Project, Tag 00MP](https://stacks.math.columbia.edu/tag/00MP), flatness over the
  fibres.
* [The Stacks Project, Tag 00R4](https://stacks.math.columbia.edu/tag/00R4), miracle flatness,
  whose proof uses the criterion along a regular element.
* H. Matsumura, *Commutative Ring Theory*, Theorems 22.3 and 22.5.
* N. Bourbaki, *Commutative Algebra*, Chapter III, §5, no. 2, Theorem 1, the infinitesimal
  criterion without Noetherian hypotheses.
* S. Bosch, W. Lütkebohmert, *Formal and rigid geometry I. Rigid spaces*, Math. Ann. 295 (1993),
  §1, Lemma 1.6, which reduces its flatness criterion to Bourbaki's under the two conditions above.
-/

public section

open TensorProduct LinearMap

section FibreInjection

open IsLocalRing

variable {A N P : Type*} [CommRing A] [IsLocalRing A]
  [AddCommGroup N] [Module A N] [Module.Finite A N]
  [AddCommGroup P] [Module A P] [Module.Flat A P]

/-- Over a local ring, a finite module `N` mapping into a flat module is free if the map
is injective after tensoring with the residue field. Compare the basis-lifting argument in the
Stacks Project, Algebra, Lemma 10.99.4 (Tag 00MH). -/
theorem LinearMap.free_of_lTensor_residueField_injective (f : N →ₗ[A] P)
    (hf : Function.Injective (f.lTensor (ResidueField A))) : Module.Free A N := by
  let k := ResidueField A
  let b := Module.Basis.ofVectorSpace k (k ⊗[A] N)
  have hmk : Function.Surjective (TensorProduct.mk A k N 1) :=
    TensorProduct.mk_surjective A N k Ideal.Quotient.mk_surjective
  choose v hv using fun i ↦ hmk (b i)
  have hspan : Submodule.span A (Set.range v) = ⊤ := span_eq_top_of_tmul_eq_basis v b hv
  have hli : LinearIndependent k (TensorProduct.mk A k P 1 ∘ f ∘ v) := by
    have he : f.baseChange k ∘ b = TensorProduct.mk A k P 1 ∘ f ∘ v := by
      funext i
      simp only [Function.comp_apply, ← hv i, LinearMap.baseChange_tmul, mk_apply]
    rw [← he]
    exact b.linearIndependent.map' (f.baseChange k) (LinearMap.ker_eq_bot.mpr hf)
  have hli' : LinearIndependent A (f ∘ v) := Module.IsLocalRing.linearIndependent_of_flat _ hli
  exact Module.Free.of_basis (Module.Basis.mk (LinearIndependent.of_comp f hli') hspan.ge)

/-- If the closed-fibre map is injective, an element whose image belongs to `I • ⊤`
already belongs to `I • ⊤` in the source. This applies to a map from a finite module to a flat
module over a local ring. Compare the reflection of membership in powers of the maximal ideal
in the proof of the Stacks Project, Algebra, Lemma 10.99.1 (Tag 00ME). -/
theorem LinearMap.mem_smul_top_of_lTensor_residueField_injective_of_apply_mem_smul_top
    (f : N →ₗ[A] P) (hf : Function.Injective (f.lTensor (ResidueField A))) (I : Ideal A)
    {x : N} (hx : f x ∈ I • (⊤ : Submodule A P)) : x ∈ I • (⊤ : Submodule A N) := by
  classical
  have : Module.Free A N := f.free_of_lTensor_residueField_injective hf
  -- Lift the ideal multiple and impose the relation identifying it with `x`.
  obtain ⟨F, _, _, _, _, g, b, hb, hgb⟩ := Submodule.exists_finite_free_of_mem_ideal_smul_top hx
  let w : N × F := (x, -b)
  let S : Submodule A (N × F) := Submodule.span A {w}
  have hw : w ∈ LinearMap.ker (f.coprod g) := by simp [w, hgb]
  have hS : S ≤ LinearMap.ker (f.coprod g) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
  let q := S.liftQ (f.coprod g) hS
  -- Factor through a finite free module; the induced map from `N` splits by the fibre test.
  have : Module.FinitePresentation A N := Module.finitePresentation_of_projective A N
  have : Module.FinitePresentation A F := Module.finitePresentation_of_projective A F
  have : Module.FinitePresentation A ((N × F) ⧸ S) :=
    Module.finitePresentation_of_surjective S.mkQ S.mkQ_surjective
      (by rw [Submodule.ker_mkQ]; exact Submodule.fg_span_singleton w)
  obtain ⟨_, u, v, huv⟩ := Module.Flat.exists_factorization_of_finitePresentation q
  let l := u ∘ₗ S.mkQ ∘ₗ LinearMap.inl A N F
  have hl : f = v ∘ₗ l := calc
    f = (f.coprod g) ∘ₗ LinearMap.inl A N F := (LinearMap.coprod_inl f g).symm
    _ = (q ∘ₗ S.mkQ) ∘ₗ LinearMap.inl A N F :=
      congrArg (· ∘ₗ LinearMap.inl A N F) (Submodule.liftQ_mkQ S (f.coprod g) hS).symm
    _ = v ∘ₗ l := by rw [huv, LinearMap.comp_assoc, LinearMap.comp_assoc]
  have hli : Function.Injective (l.lTensor (ResidueField A)) := by
    rw [hl, LinearMap.lTensor_comp] at hf
    exact Function.Injective.of_comp (g := l.lTensor (ResidueField A)) hf
  obtain ⟨r, hr⟩ := (split_injective_iff_lTensor_residueField_injective l).mpr hli
  -- The retraction sends the lift of the ideal multiple to `x` since it kills the relation.
  let t := r ∘ₗ u ∘ₗ S.mkQ
  have ht (y : N) : t (y, 0) = y := LinearMap.congr_fun hr y
  have hq : S.mkQ w = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton w))
  have htw : t w = 0 := by simp only [t, LinearMap.comp_apply, hq, map_zero]
  have hsub : (x, (0 : F)) - (0, b) = w := by simp [w]
  have he : x - t (0, b) = 0 := calc
    x - t (0, b) = t (x, 0) - t (0, b) := by rw [ht]
    _ = t w := by rw [← map_sub, hsub]
    _ = 0 := htw
  have htb : t (0, b) ∈ I • (⊤ : Submodule A N) :=
    Submodule.smul_top_le_comap_smul_top I (t ∘ₗ LinearMap.inr A N F) hb
  exact (sub_eq_zero.mp he).symm ▸ htb

/-- A map from a finite module to a flat module over a local ring `A` is injective
if it is injective after tensoring with `ResidueField A`. This extends the injectivity conclusion of
the Stacks Project, Algebra, Lemma 10.99.1 (Tag 00ME), in the identity-map case. -/
theorem LinearMap.injective_of_lTensor_residueField_injective (f : N →ₗ[A] P)
    (hf : Function.Injective (f.lTensor (ResidueField A))) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro x hx
  have hx' : f x ∈ (⊥ : Ideal A) • (⊤ : Submodule A P) := by
    simpa only [Submodule.bot_smul, Submodule.mem_bot, LinearMap.mem_ker] using hx
  simpa only [Submodule.bot_smul] using
    f.mem_smul_top_of_lTensor_residueField_injective_of_apply_mem_smul_top hf ⊥ hx'

/-- The cokernel `P ⧸ LinearMap.range f` of a map from a finite module into a flat module
over a local ring is flat if the closed-fibre map is injective. This extends the flatness conclusion
of the Stacks Project, Algebra, Lemma 10.99.1 (Tag 00ME), in the identity-map case. -/
theorem LinearMap.flat_quotient_range_of_lTensor_residueField_injective (f : N →ₗ[A] P)
    (hf : Function.Injective (f.lTensor (ResidueField A))) :
    Module.Flat A (P ⧸ LinearMap.range f) := by
  apply Module.Flat.of_surjective_of_ker_inf_smul_top_le (LinearMap.range f).mkQ
    (LinearMap.range f).mkQ_surjective
  rw [Submodule.ker_mkQ]
  rintro I _ _ ⟨⟨x, rfl⟩, hx⟩
  have h := f.mem_smul_top_of_lTensor_residueField_injective_of_apply_mem_smul_top hf I hx
  have hm := Submodule.mem_map_of_mem h (f := f)
  rwa [Submodule.map_smul'', Submodule.map_top] at hm

end FibreInjection

section FibreInjectionMaximal

variable {R N P : Type*} [CommRing R] [AddCommGroup N] [Module R N] [Module.Finite R N]
  [AddCommGroup P] [Module R P] [Module.Flat R P]

/-- A map from a finite module to a flat module is injective if it is injective after tensoring
with the residue field of every maximal ideal. -/
theorem LinearMap.injective_of_forall_lTensor_residueField_injective (f : N →ₗ[R] P)
    (hf : ∀ (I : Ideal R) [I.IsMaximal], Function.Injective (f.lTensor I.ResidueField)) :
    Function.Injective f := by
  intro x y hxy
  refine Module.eq_of_localization_maximal (fun I _ ↦ Localization.AtPrime I ⊗[R] N)
    (fun I _ ↦ TensorProduct.mk R (Localization.AtPrime I) N 1) x y fun I _ ↦ ?_
  apply (f.baseChange (Localization.AtPrime I)).injective_of_lTensor_residueField_injective
    ((f.injective_lTensor_baseChange_iff _ I.ResidueField).2 (hf I))
  simp [hxy]

/-- **Fibrewise criterion for a flat cokernel.** The cokernel of a map from a finite module to a
flat module is flat if the map is injective after tensoring with the residue field of every
maximal ideal. -/
theorem LinearMap.flat_quotient_range_of_forall_lTensor_residueField_injective (f : N →ₗ[R] P)
    (hf : ∀ (I : Ideal R) [I.IsMaximal], Function.Injective (f.lTensor I.ResidueField)) :
    Module.Flat R (P ⧸ LinearMap.range f) := by
  refine Module.flat_of_isLocalized_maximal R _
    (fun I _ ↦ Localization.AtPrime I ⊗[R] (P ⧸ LinearMap.range f))
    (fun I _ ↦ TensorProduct.mk R (Localization.AtPrime I) _ 1) fun I _ ↦ ?_
  let A := Localization.AtPrime I
  have := (f.baseChange A).flat_quotient_range_of_lTensor_residueField_injective
    ((f.injective_lTensor_baseChange_iff A I.ResidueField).2 (hf I))
  have : Module.Flat A (A ⊗[R] (P ⧸ LinearMap.range f)) :=
    .of_linearEquiv (f.cokernelBaseChangeEquiv (S := A))
  exact Module.Flat.trans R A _

end FibreInjectionMaximal

section JointFibreInjection

universe v

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `u` kills `y` after tensoring with `Q`, then it kills the image of `y` under a map `Q → Q'`
after tensoring with `Q'`. -/
theorem LinearMap.lTensor_rTensor_eq_zero {R M N Q Q' : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid Q] [Module R Q]
    [AddCommMonoid Q'] [Module R Q'] (u : M →ₗ[R] N) (f : Q →ₗ[R] Q') {y : Q ⊗[R] M}
    (hy : u.lTensor Q y = 0) : u.lTensor Q' (f.rTensor M y) = 0 := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, hy, map_zero]

/-- Let `N` be flat and let `Q → Q'` be injective. If `u : M → N` kills the image of `y` in
`Q' ⊗ M` after tensoring with `Q'`, then it kills `y` after tensoring with `Q`. -/
theorem Module.Flat.lTensor_eq_zero_of_rTensor {N Q Q' : Type*} [AddCommGroup N] [Module R N]
    [Module.Flat R N] [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
    (u : M →ₗ[R] N) {f : Q →ₗ[R] Q'} (hf : Function.Injective f) {y : Q ⊗[R] M}
    (hy : u.lTensor Q' (f.rTensor M y) = 0) : u.lTensor Q y = 0 := by
  refine (injective_iff_map_eq_zero _).mp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := N) f hf) _ ?_
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, hy]

/-- **Joint injectivity can be tested on the fibres.** Let `u_j : M → N_j` be maps between flat
modules over a Noetherian ring `R`. If for every prime `p` the zero vector is the only element of
`κ(p) ⊗ M` that all `u_j` kill, then the same holds in `Q ⊗ M` for every `R`-module `Q`. The modules
need not be finite. For a finite `Q` this is an induction along a filtration of `Q` with quotients
`R ⧸ p`, each of which embeds into `κ(p)`.

The ring has to be Noetherian. Let `V` be a valuation ring of rank one whose maximal ideal `m` is
idempotent, and let `x ∈ m` be nonzero. Over `V ⧸ (x)`, whose only prime ideal is `m ⧸ (x)`, the
module `m ⧸ x m` is flat and nonzero, and its fibre is zero. So the zero map on it is injective on
the only fibre. -/
theorem Module.Flat.eq_zero_of_forall_lTensor_eq_zero [IsNoetherianRing R] [Module.Flat R M]
    {J : Sort*} {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [∀ j, Module.Flat R (N j)] (u : ∀ j, M →ₗ[R] N j)
    (h : ∀ (p : Ideal R) [p.IsPrime] (x : p.ResidueField ⊗[R] M),
      (∀ j, (u j).lTensor p.ResidueField x = 0) → x = 0)
    {Q : Type v} [AddCommGroup Q] [Module R Q] {x : Q ⊗[R] M}
    (hx : ∀ j, (u j).lTensor Q x = 0) : x = 0 := by
  have of_finite (Q₁ : Type v) [AddCommGroup Q₁] [Module R Q₁] (hfin : Module.Finite R Q₁) :
      ∀ y : Q₁ ⊗[R] M, (∀ j, (u j).lTensor Q₁ y = 0) → y = 0 := by
    refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R hfin
      (motive := fun N _ _ _ ↦ ∀ y : N ⊗[R] M, (∀ j, (u j).lTensor N y = 0) → y = 0) ?_ ?_ ?_
    · exact fun N _ _ _ _ y _ ↦ Subsingleton.elim _ _
    · intro Q _ _ _ p e y hy
      let f : Q →ₗ[R] p.asIdeal.ResidueField :=
        (IsScalarTower.toAlgHom R (R ⧸ p.asIdeal) p.asIdeal.ResidueField).toLinearMap ∘ₗ
          e.toLinearMap
      have hf : Function.Injective f :=
        p.asIdeal.injective_algebraMap_quotient_residueField.comp e.injective
      exact (injective_iff_map_eq_zero _).mp
        (Module.Flat.rTensor_preserves_injective_linearMap (M := M) f hf) _
        (h p.asIdeal _ fun j ↦ (u j).lTensor_rTensor_eq_zero f (hy j))
    · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ y hy
      obtain ⟨z, rfl⟩ := (_root_.rTensor_exact M hfg hg y).mp
        (h₃ _ fun j ↦ (u j).lTensor_rTensor_eq_zero g (hy j))
      rw [h₁ z fun j ↦ lTensor_eq_zero_of_rTensor (u j) hf (hy j), map_zero]
  obtain ⟨Q', hfin, hQ'⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite {x}
    (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := hQ' rfl
  rw [of_finite _ hfin y fun j ↦ lTensor_eq_zero_of_rTensor (u j) Q'.injective_subtype (hx j),
    map_zero]

end JointFibreInjection

universe uTensorCriterion

namespace Module

variable {R : Type uTensorCriterion} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `M` is flat over `R`, then `M ⧸ x M` is flat over `R ⧸ (x)`. -/
instance Flat.quotSMulTop [Flat R M] (x : R) : Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  .of_linearEquiv ((QuotSMulTop.equivQuotTensor x M).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective)

/-- If `M` is flat over `R`, then `M ⧸ I M` is flat over `R ⧸ I`. -/
instance Flat.quotient_smul_top [Flat R M] (I : Ideal R) :
    Flat (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) :=
  .of_linearEquiv ((quotTensorEquivQuotSMul M I).symm.extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective)

/-! ### The local criterion -/

/-- Let `I` be an ideal of `R` such that, for every finitely generated ideal `J`, the `I`-adic
topology of `R` induces the `I`-adic topology of `J` and `J ⊗[R] M` is `I`-adically separated. If
for every `n` the kernel of `J ⊗[R] M → M` comes from `(J ⊓ I ^ n) ⊗[R] M`, then `M` is flat over
`R`. -/
private theorem Flat.of_forall_mem_range_rTensor_inclusion_inf_pow_of_isHausdorff {I : Ideal R}
    (hinf : ∀ J : Ideal R, J.FG → ∀ n, ∃ m, J ⊓ I ^ m ≤ I ^ n • J)
    (hsep : ∀ J : Ideal R, J.FG → IsHausdorff I (J ⊗[R] M))
    (hker : ∀ (n : ℕ) (J : Ideal R) (t : J ⊗[R] M), J.subtype.rTensor M t = 0 →
      t ∈ range ((Submodule.inclusion (inf_le_left : J ⊓ I ^ n ≤ J)).rTensor M)) :
    Flat R M := by
  refine Flat.iff_rTensor_injective.mpr fun J hJ ↦ (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  -- `t` is divisible by every power of `I` in `J ⊗[R] M`, which is `I`-adically separated.
  refine (hsep J hJ).haus t fun n ↦ SModEq.zero.mpr ?_
  obtain ⟨m, hm⟩ := hinf J hJ n
  obtain ⟨u, rfl⟩ := hker m J t ht
  have hcomp : Submodule.inclusion Submodule.smul_le_right ∘ₗ Submodule.inclusion hm =
      Submodule.inclusion (inf_le_left : J ⊓ I ^ m ≤ J) := by
    ext; simp
  refine (range_rTensor_inclusion_smul (I ^ n) J).le ⟨(Submodule.inclusion hm).rTensor M u, ?_⟩
  rw [← rTensor_comp_apply, hcomp]

/-- Let `R` and `S` be Noetherian, `M` a finite `S`-module and `I` an ideal of `R` with `I S` in the
Jacobson radical of `S`. If for every `n` the kernel of `J ⊗[R] M → M` comes from
`(J ⊓ I ^ n) ⊗[R] M`, then `M` is flat over `R`: by Artin–Rees and Krull's intersection theorem. -/
private theorem Flat.of_forall_mem_range_rTensor_inclusion_inf_pow [IsNoetherianRing R]
    {S : Type*} [CommRing S] [IsNoetherianRing S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M] {I : Ideal R} (hIS : I.map (algebraMap R S) ≤ Ring.jacobson S)
    (hker : ∀ (n : ℕ) (J : Ideal R) (t : J ⊗[R] M), J.subtype.rTensor M t = 0 →
      t ∈ range ((Submodule.inclusion (inf_le_left : J ⊓ I ^ n ≤ J)).rTensor M)) :
    Flat R M := by
  refine of_forall_mem_range_rTensor_inclusion_inf_pow_of_isHausdorff (I := I)
    (fun J _ n ↦ ?_) (fun J _ ↦ ⟨fun t ht ↦ ?_⟩) hker
  · -- Artin–Rees: `J ⊓ I ^ (n + k) ≤ I ^ n J`.
    obtain ⟨k, hk⟩ := I.exists_inf_pow_add_le_pow_smul J
    exact ⟨n + k, hk n⟩
  · -- Krull's intersection theorem for the finite `S`-module `M ⊗[R] J`, which `S` acts on through
    -- the left factor; it receives `t` through the symmetry of the tensor product.
    have hcomm (n : ℕ) : TensorProduct.comm R J M t ∈ (I ^ n • ⊤ : Submodule R (M ⊗[R] J)) :=
      Submodule.smul_top_le_comap_smul_top _ (TensorProduct.comm R J M).toLinearMap
        (SModEq.zero.mp (ht n))
    set IS := I.map (algebraMap R S)
    have hle (n : ℕ) : (I ^ n • ⊤ : Submodule R (M ⊗[R] J)) ≤
        (IS ^ n • (⊤ : Submodule S (M ⊗[R] J))).restrictScalars R := by
      rw [← Ideal.map_pow, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
    have hbot := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson IS hIS (M := M ⊗[R] J)
    have : TensorProduct.comm R J M t ∈ ⨅ n : ℕ, IS ^ n • (⊤ : Submodule S (M ⊗[R] J)) :=
      Submodule.mem_iInf _ |>.mpr fun n ↦ hle n (hcomm n)
    simpa [hbot] using this

/-- **Local criterion for flatness**, infinitesimal form without Noetherian hypotheses
(Bourbaki, *Commutative Algebra*, III §5.2, Theorem 1, (iii) ⇒ (i)). Let `I` be an ideal of `R`
such that, for every finitely generated ideal `J` of `R`,
1. the `I`-adic topology of `R` induces the `I`-adic topology of `J`: for every `n` there is `m`
   with `J ⊓ I ^ m ≤ I ^ n J`, and
2. `J ⊗[R] M` is `I`-adically separated.

If `M ⧸ I ^ n M` is flat over `R ⧸ I ^ n` for every `n`, then `M` is flat over `R`. Over a
Noetherian ring the two conditions are the Artin–Rees lemma and Krull's intersection theorem
(`Module.Flat.of_forall_flat_quotient_pow`). -/
theorem Flat.of_forall_flat_quotient_pow_of_isHausdorff {I : Ideal R}
    (hinf : ∀ J : Ideal R, J.FG → ∀ n, ∃ m, J ⊓ I ^ m ≤ I ^ n • J)
    (hsep : ∀ J : Ideal R, J.FG → IsHausdorff I (J ⊗[R] M))
    (hflat : ∀ n, Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M))) : Flat R M :=
  of_forall_mem_range_rTensor_inclusion_inf_pow_of_isHausdorff hinf hsep fun n _ _ ht ↦
    have := hflat n
    (I ^ n).mem_range_rTensor_inclusion_inf_of_flat ht

/-- Under the hypotheses of `Module.Flat.of_forall_flat_quotient_pow_of_isHausdorff`, `M` is flat
over `R` if and only if `M ⧸ I ^ n M` is flat over `R ⧸ I ^ n` for every `n`. -/
theorem flat_iff_forall_flat_quotient_pow_of_isHausdorff {I : Ideal R}
    (hinf : ∀ J : Ideal R, J.FG → ∀ n, ∃ m, J ⊓ I ^ m ≤ I ^ n • J)
    (hsep : ∀ J : Ideal R, J.FG → IsHausdorff I (J ⊗[R] M)) :
    Flat R M ↔ ∀ n, Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M)) :=
  ⟨fun _ _ ↦ inferInstance, Flat.of_forall_flat_quotient_pow_of_isHausdorff hinf hsep⟩

/-- **Local criterion for flatness**, infinitesimal form (Matsumura, Theorem 22.3, (4) ⇒ (1)). Let
`R` and `S` be Noetherian, `M` a finite `S`-module and `I` an ideal of `R` with `I S` in the
Jacobson radical of `S`. If `M ⧸ I ^ n M` is flat over `R ⧸ I ^ n` for every `n`, then `M` is flat
over `R`. -/
theorem Flat.of_forall_flat_quotient_pow [IsNoetherianRing R] {S : Type*} [CommRing S]
    [IsNoetherianRing S] [Algebra R S] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    {I : Ideal R} (hIS : I.map (algebraMap R S) ≤ Ring.jacobson S)
    (hflat : ∀ n, Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M))) : Flat R M :=
  of_forall_mem_range_rTensor_inclusion_inf_pow hIS fun n _ _ ht ↦
    have := hflat n
    (I ^ n).mem_range_rTensor_inclusion_inf_of_flat ht

/-- Under the hypotheses of `Module.Flat.of_forall_flat_quotient_pow`, `M` is flat over `R` if and
only if `M ⧸ I ^ n M` is flat over `R ⧸ I ^ n` for every `n`. -/
theorem flat_iff_forall_flat_quotient_pow [IsNoetherianRing R] {S : Type*} [CommRing S]
    [IsNoetherianRing S] [Algebra R S] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    {I : Ideal R} (hIS : I.map (algebraMap R S) ≤ Ring.jacobson S) :
    Flat R M ↔ ∀ n, Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M)) :=
  ⟨fun _ _ ↦ inferInstance, Flat.of_forall_flat_quotient_pow hIS⟩

section

variable {I : Ideal R} [Flat (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))]

/-- **Local criterion for flatness** (Stacks, Tag 00ML). Let `R` and `S` be Noetherian, `M` a finite
`S`-module and `I` an ideal of `R` with `I S` in the Jacobson radical of `S`. If `I ⊗[R] M → M` is
injective, that is `Tor₁ᴿ(R ⧸ I, M) = 0`, and `M ⧸ I M` is flat over `R ⧸ I`, then `M` is flat over
`R`. -/
@[stacks 00ML "with `I S` in the Jacobson radical in place of a local homomorphism"]
theorem Flat.of_subtype_rTensor_injective [IsNoetherianRing R] {S : Type*} [CommRing S]
    [IsNoetherianRing S] [Algebra R S] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (hIS : I.map (algebraMap R S) ≤ Ring.jacobson S)
    (hI : Function.Injective (I.subtype.rTensor M)) : Flat R M :=
  of_forall_mem_range_rTensor_inclusion_inf_pow hIS fun n _ _ ht ↦
    I.mem_range_rTensor_inclusion_inf_pow hI n ht

end

/-- If tensoring with `M` preserves submodule inclusions of modules annihilated by `I`, then
`M ⧸ I M` is flat over `R ⧸ I`. No finiteness or Noetherian hypothesis is required. -/
theorem Flat.quotient_of_lTensor_injective (I : Ideal R)
    (h : ∀ (N : Type uTensorCriterion) [AddCommGroup N] [Module R N],
      (∀ r ∈ I, ∀ n : N, r • n = 0) →
        ∀ N' : Submodule R N, Function.Injective (N'.subtype.lTensor M)) :
    Module.Flat (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) := by
  let Q := M ⧸ I • (⊤ : Submodule R M)
  rw [Module.Flat.iff_lTensor_injective']
  intro J
  have hN (r : R) (hr : r ∈ I) (n : R ⧸ I) : r • n = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr,
      zero_mul]
  have hJ (r : R) (hr : r ∈ I) (n : J) : r • n = 0 := Subtype.ext (hN r hr n)
  have hM := h (R ⧸ I) hN (J.restrictScalars R)
  let π := (I • (⊤ : Submodule R M)).mkQ
  have hπ := quotient_tensor_bijective (M := M) I hJ
  have hπ' := quotient_tensor_bijective (M := M) I hN
  have hQ : Function.Injective ((J.subtype.restrictScalars R).lTensor Q) := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := hπ.2 x
    obtain ⟨y, rfl⟩ := hπ.2 y
    apply congrArg (π.rTensor J)
    apply hM
    apply hπ'.1
    exact ((LinearMap.lTensor_rTensor_comm π (J.subtype.restrictScalars R) x).symm.trans
      hxy).trans (LinearMap.lTensor_rTensor_comm π (J.subtype.restrictScalars R) y)
  let e := quotientScalarEquiv I Q J
  intro x y hxy
  apply e.injective
  apply hQ
  rw [← quotientScalarEquiv_lTensor, ← quotientScalarEquiv_lTensor, hxy]

/-- If `x` is `M`-regular and `M ⧸ x M` is flat over `R ⧸ (x)`, then `M ⧸ xⁿ M` is flat over
`R ⧸ (xⁿ)` for every `n`. No finiteness or Noetherian hypothesis is required, and `M` itself need
not be flat over `R`. -/
theorem Flat.quotient_span_singleton_pow_smul_top {x : R} (reg : IsSMulRegular M x)
    [Flat (R ⧸ Ideal.span {x}) (M ⧸ Ideal.span {x} • (⊤ : Submodule R M))] (n : ℕ) :
    Flat (R ⧸ Ideal.span {x ^ n}) (M ⧸ Ideal.span {x ^ n} • (⊤ : Submodule R M)) :=
  Flat.quotient_of_lTensor_injective _ fun N _ _ hN N' ↦
    LinearMap.lTensor_injective_of_pow_smul_mem_range reg N'.injective_subtype (m := n) fun y ↦ by
      rw [hN _ (Ideal.mem_span_singleton_self _)]
      exact Submodule.zero_mem _

/-- A finite module over a Noetherian algebra is flat if tensoring preserves inclusions of
modules annihilated by `I` and the inclusion of `I`, provided `I S` lies in the Jacobson radical.
This is the local flatness criterion with quotient flatness expressed as a tensor test. -/
theorem Flat.of_lTensor_injective [IsNoetherianRing R]
    {S : Type*} [CommRing S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    [IsNoetherianRing S] [Module.Finite S M] (I : Ideal R)
    (hIS : I.map (algebraMap R S) ≤ Ring.jacobson S)
    (h : ∀ (N : Type uTensorCriterion) [AddCommGroup N] [Module R N],
      (∀ r ∈ I, ∀ n : N, r • n = 0) →
        ∀ N' : Submodule R N, Function.Injective (N'.subtype.lTensor M))
    (hI : Function.Injective (I.subtype.lTensor M)) : Module.Flat R M := by
  have : Module.Flat (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) :=
    Flat.quotient_of_lTensor_injective I h
  exact Module.Flat.of_subtype_rTensor_injective hIS
    ((LinearMap.lTensor_inj_iff_rTensor_inj M I.subtype).mp hI)

/-- **Flatness over the fibres** (Stacks, Tag 00MP). Let `R → S → T` be ring maps with `S` and `T`
Noetherian, let `M` be a finite `T`-module which is flat over `R`, and let `J` be an ideal of `R`
with `J T` in the Jacobson radical of `T`. If `M ⧸ J M` is flat over `S ⧸ J S`, then `M` is flat
over `S`. -/
@[stacks 00MP "with `J T` in the Jacobson radical in place of local homomorphisms"]
theorem Flat.of_flat_quotient_map {S T : Type*} [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module S M] [IsScalarTower R S M] [CommRing T] [IsNoetherianRing T]
    [Algebra S T] [Module T M] [IsScalarTower S T M] [Module.Finite T M] [Flat R M] {J : Ideal R}
    (hJ : (J.map (algebraMap R S)).map (algebraMap S T) ≤ Ring.jacobson T)
    [Flat (S ⧸ J.map (algebraMap R S)) (M ⧸ J.map (algebraMap R S) • (⊤ : Submodule S M))] :
    Flat S M :=
  of_subtype_rTensor_injective hJ J.map_subtype_rTensor_injective_of_flat

open _root_.IsLocalRing in
/-- For a local homomorphism `A → B` of local rings with `B` Noetherian, a finite `B`-module `N`
flat over `A` is free over `B` if `N ⧸ 𝔪_A N` is free over `B ⧸ 𝔪_A B`. -/
theorem Free.of_free_closed_fiber {A B N : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] [Module.Finite B N] [Module.Flat A N]
    [Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (N ⧸ (maximalIdeal A).map (algebraMap A B) • (⊤ : Submodule B N))] :
    Module.Free B N := by
  have hJ : ((maximalIdeal A).map (algebraMap A B)).map (algebraMap B B) ≤
      Ring.jacobson B := by
    simpa only [Algebra.algebraMap_self, Ideal.map_id, ringJacobson_eq_maximalIdeal] using
      map_maximalIdeal_le (algebraMap A B)
  have : Module.Flat B N := Module.Flat.of_flat_quotient_map (R := A) (T := B) hJ
  exact Module.free_of_flat_of_isLocalRing

/-! ### Along a regular element -/

variable {x : R}

/-- **Local criterion for flatness** along a regular element (Stacks, Tag 00ML, for the ideal
`(x)`). Let `R` and `S` be Noetherian, `M` a finite `S`-module and `x ∈ R` with image in the
Jacobson radical of `S`. If `x` is `M`-regular and `M ⧸ x M` is flat over `R ⧸ (x)`, then `M` is
flat over `R`. -/
@[stacks 00ML "the case of a principal ideal"]
theorem Flat.of_flat_quotSMulTop [IsNoetherianRing R] {S : Type*} [CommRing S]
    [IsNoetherianRing S] [Algebra R S] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (hx : algebraMap R S x ∈ Ring.jacobson S) (reg : IsSMulRegular M x)
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] : Flat R M := by
  have : Flat (R ⧸ Ideal.span {x}) (M ⧸ Ideal.span {x} • (⊤ : Submodule R M)) :=
    .of_linearEquiv ((Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x ⊤)
      ).extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  refine of_subtype_rTensor_injective (S := S) ?_ reg.span_singleton_subtype_rTensor_injective
  simpa [Ideal.map_span, Ideal.span_singleton_le_iff_mem] using hx

/-- **Local criterion for flatness** along a regular element, for a local homomorphism `R → S` of
Noetherian local rings (Stacks, Lemma 10.99.10 (00ML), for the ideal `(x)`): if `x` lies in the
maximal ideal of `R`, is `M`-regular, and `M ⧸ x M` is flat over `R ⧸ (x)`, then the finite
`S`-module `M` is flat over `R`. -/
@[stacks 00ML "the case of a principal ideal"]
theorem Flat.of_flat_quotSMulTop_of_isLocalHom [IsLocalRing R] [IsNoetherianRing R] {S : Type*}
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (hx : x ∈ IsLocalRing.maximalIdeal R) (reg : IsSMulRegular M x)
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] : Flat R M :=
  of_flat_quotSMulTop (S := S) (by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact map_nonunit (algebraMap R S) x hx) reg

/-- For an `M`-regular element `x` as in `Module.Flat.of_flat_quotSMulTop`, `M ⧸ x M` is flat over
`R ⧸ (x)` if and only if `M` is flat over `R`. -/
theorem flat_quotSMulTop_iff_flat [IsNoetherianRing R] {S : Type*} [CommRing S]
    [IsNoetherianRing S] [Algebra R S] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (hx : algebraMap R S x ∈ Ring.jacobson S) (reg : IsSMulRegular M x) :
    Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M) ↔ Flat R M :=
  ⟨fun _ ↦ Flat.of_flat_quotSMulTop hx reg, fun _ ↦ inferInstance⟩

/-- For an `R`-algebra `S` and `x ∈ R`, the reduction `S ⧸ x S` is flat over `R ⧸ (x)` as soon as
the quotient of `S` by the extended ideal `(x) S` is: the two are the same `R ⧸ (x)`-module. -/
theorem Flat.quotSMulTop_of_flat_quotient_map {S : Type*} [CommRing S] [Algebra R S]
    [Flat (R ⧸ Ideal.span {x}) (S ⧸ (Ideal.span {x}).map (algebraMap R S))] :
    Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x S) :=
  .of_linearEquiv <| (Submodule.quotEquivOfEq _
    (((Ideal.span {x}).map (algebraMap R S)).restrictScalars R)
    (by rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map]) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv R _).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

/-! ### Along a regular element of the algebra -/

open Pointwise in
/-- **Flatness along a regular element of the algebra.** Let `S` be a Noetherian `R`-algebra, `M`
a finite `S`-module and `x` an `M`-regular element of the Jacobson radical of `S`. If `M ⧸ x M` is
flat over `R`, then so is `M`. Unlike `Module.Flat.of_flat_quotSMulTop`, the element `x` need not
come from `R`, and `R` need not be Noetherian. -/
theorem Flat.of_flat_quotSMulTop_of_isSMulRegular {S : Type*} [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module S M] [IsScalarTower R S M] [Module.Finite S M] {x : S}
    (hx : x ∈ Ring.jacobson S) (reg : IsSMulRegular M x)
    [Flat R (QuotSMulTop x M)] : Flat R M := by
  refine Flat.iff_lTensor_injective.mpr fun I hI ↦ ?_
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  -- The kernel of `M ⊗ I → M ⊗ R` is a finite `S`-module; Nakayama shows that it vanishes.
  let f : M ⊗[R] I →ₗ[S] M ⊗[R] R := AlgebraTensorModule.lTensor S M I.subtype
  suffices hK : LinearMap.ker f = ⊥ from fun a b h ↦ LinearMap.ker_eq_bot.mp hK h
  let π : M →ₗ[R] QuotSMulTop x M := (x • (⊤ : Submodule S M)).mkQ.restrictScalars R
  let μ : M →ₗ[R] M := (LinearMap.lsmul S M x).restrictScalars R
  have hexact : Function.Exact μ π := fun m ↦ by
    rw [LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists]
    simp [μ]
  have hπ : Function.Surjective π := Submodule.mkQ_surjective (x • (⊤ : Submodule S M))
  have hμ (k : M ⊗[R] I) : μ.rTensor I k = x • k := by
    induction k with
    | tmul m i => simp [μ, TensorProduct.smul_tmul']
    | add a b ha hb => simp [ha, hb, smul_add]
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {x}) _
    (IsNoetherian.noetherian _) (fun k hk ↦ ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  -- The image of `k` in `(M ⧸ x M) ⊗ I` dies in `(M ⧸ x M) ⊗ R`, hence vanishes by flatness.
  have hπk : π.rTensor I k = 0 := by
    apply Flat.lTensor_preserves_injective_linearMap (M := QuotSMulTop x M) I.subtype
      Subtype.val_injective
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
    simp only [LinearMap.mem_ker, f, AlgebraTensorModule.coe_lTensor] at hk
    rw [hk, map_zero]
  -- By right exactness `k = x • k'`, and `k'` lies in the kernel since `x` is `M`-regular.
  obtain ⟨k', rfl⟩ := (_root_.rTensor_exact I hexact hπ k).mp hπk
  rw [hμ] at hk ⊢
  refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) ?_
  rw [LinearMap.mem_ker, map_smul] at hk
  rw [LinearMap.mem_ker, ← (AlgebraTensorModule.rid R S M).map_eq_zero_iff]
  refine reg ?_
  simp only [smul_zero, ← map_smul, hk, map_zero]

end Module

open IsLocalRing in
/-- Let `g : R → S` and `f : S → T` be ring homomorphisms of local rings, with `S` and `T`
Noetherian and `f` local. If `f ∘ g` is flat and `g` maps the maximal ideal of `R` onto a generating
set of the maximal ideal of `S`, then `f` is flat. This is flatness over the fibres
(`Module.Flat.of_flat_quotient_map`), whose fibre condition holds because `S ⧸ 𝔪_R S` is a field.
Unlike the module version, it applies to endomorphisms such as Frobenius. -/
theorem RingHom.Flat.of_comp_of_map_maximalIdeal_eq {R S T : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [CommRing T] [IsLocalRing T]
    [IsNoetherianRing T] (g : R →+* S) (f : S →+* T) [IsLocalHom f] (hfg : (f.comp g).Flat)
    (hg : (maximalIdeal R).map g = maximalIdeal S) : f.Flat := by
  algebraize [g, f, f.comp g]
  let _ := Ideal.Quotient.field (maximalIdeal S)
  have : Module.Flat (S ⧸ maximalIdeal S) (T ⧸ maximalIdeal S • (⊤ : Submodule S T)) :=
    inferInstance
  have hg' : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := hg
  rw [← hg'] at this
  refine Module.Flat.of_flat_quotient_map (R := R) (M := T) (T := T) (J := maximalIdeal R) ?_
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact (Ideal.map_mono hg.le).trans (map_maximalIdeal_le f)

open IsLocalRing RingTheory.Sequence Pointwise

namespace Module

universe u v

/-- The induction on the length behind `Module.Flat.of_isWeaklyRegular_map_algebraMap`, stated for
all local homomorphisms in the given universes so that it applies to `R ⧸ (x) → S ⧸ x S`. -/
private theorem flat_of_isWeaklyRegular_map_algebraMap_aux (n : ℕ) :
    ∀ (R : Type u) (S : Type v) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing S]
      [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
      (rs : List R), rs.length = n → Ideal.ofList rs = maximalIdeal R →
      IsWeaklyRegular S (rs.map (algebraMap R S)) → Flat R S := by
  induction n with
  | zero =>
    intro R S _ _ _ _ _ _ _ _ rs hn hrs _
    obtain rfl := List.length_eq_zero_iff.1 hn
    have hR : IsField R := isField_iff_maximalIdeal_eq.2 (by simpa using hrs.symm)
    exact RingHom.flat_algebraMap_iff.1 (RingHom.Flat.of_isField hR _)
  | succ n ih =>
    intro R S _ _ _ _ _ _ _ _ rs hn hrs hreg
    obtain ⟨x, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    rw [List.map_cons, isWeaklyRegular_cons_iff] at hreg
    obtain ⟨reg, hreg⟩ := hreg
    have hx : x ∈ maximalIdeal R := hrs ▸ Ideal.subset_span List.mem_cons_self
    set I := Ideal.span {x}
    set J := I.map (algebraMap R S)
    have hJ : J = Ideal.span {algebraMap R S x} := by
      simp only [J, I, Ideal.map_span, Set.image_singleton]
    have hJm : J ≤ maximalIdeal S := hJ ▸ (Ideal.span_singleton_le_iff_mem _).2
      (map_nonunit (algebraMap R S) x hx)
    have : Nontrivial (R ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
        ((Ideal.span_singleton_le_iff_mem _).2 hx))
    have : Nontrivial (S ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hJm)
    have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalRing (S ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (algebraMap (R ⧸ I) (S ⧸ J)) := ⟨fun a ha ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (isUnit_of_map_unit (algebraMap R S) a
        (isUnit_of_map_unit (Ideal.Quotient.mk J) _ ha)).map _⟩
    -- The inductive hypothesis applies to `R ⧸ (x) → S ⧸ x S`.
    have hrs' : Ideal.ofList (rs.map (Ideal.Quotient.mk I)) = maximalIdeal (R ⧸ I) := by
      rw [← Ideal.map_ofList, ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
        ← hrs, Ideal.ofList_cons, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
    have eS : QuotSMulTop (algebraMap R S x) S ≃ₗ[S] S ⧸ J := Submodule.quotEquivOfEq _ _ <| by
      rw [hJ, ← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    have hreg' : IsWeaklyRegular (S ⧸ J)
        ((rs.map (Ideal.Quotient.mk I)).map (algebraMap (R ⧸ I) (S ⧸ J))) := by
      rw [List.map_map]
      have := (isWeaklyRegular_map_algebraMap_iff (R := S) (S := S ⧸ J) (M := S ⧸ J)
        (rs.map (algebraMap R S))).2 ((eS.isWeaklyRegular_congr _).1 hreg)
      rwa [List.map_map] at this
    have : Flat (R ⧸ I) (S ⧸ J) := ih _ _ _ (by simpa using hn) hrs' hreg'
    -- Hence `S ⧸ x S` is flat over `R ⧸ (x)`, and the local criterion lifts this to `S`.
    have : Flat (R ⧸ I) (QuotSMulTop x S) := Flat.quotSMulTop_of_flat_quotient_map
    exact Flat.of_flat_quotSMulTop_of_isLocalHom (S := S) hx
      ((isSMulRegular_algebraMap_iff (A := S)).1 reg)

variable {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing S]
  [IsLocalRing S] [IsNoetherianRing S]

/-- **Flatness from a regular sequence.** Let `R → S` be a local homomorphism of Noetherian local
rings. If `r₁, …, rₙ` generate the maximal ideal of `R` and their images form a weakly `S`-regular
sequence, then `S` is flat over `R`. This iterates the local criterion
`Module.Flat.of_flat_quotSMulTop_of_isLocalHom` along the sequence. -/
theorem Flat.of_isWeaklyRegular_map_algebraMap [Algebra R S] [IsLocalHom (algebraMap R S)]
    {rs : List R} (hrs : Ideal.ofList rs = maximalIdeal R)
    (hreg : IsWeaklyRegular S (rs.map (algebraMap R S))) : Flat R S :=
  flat_of_isWeaklyRegular_map_algebraMap_aux _ R S rs rfl hrs hreg

end Module

/-- **Flatness from a regular sequence**, for a local homomorphism `f : R →+* S` of Noetherian
local rings: if `r₁, …, rₙ` generate the maximal ideal of `R` and `f r₁, …, f rₙ` is a weakly
`S`-regular sequence, then `f` is flat. Unlike `Module.Flat.of_isWeaklyRegular_map_algebraMap`,
this applies to endomorphisms, such as Frobenius, without an algebra structure of `R` over
itself. -/
theorem RingHom.Flat.of_isWeaklyRegular_map {R S : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (f : R →+* S)
    [IsLocalHom f] {rs : List R} (hrs : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular S (rs.map f)) : f.Flat := by
  algebraize [f]
  exact Module.Flat.of_isWeaklyRegular_map_algebraMap (R := R) (S := S) hrs hreg
