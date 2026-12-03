/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Length

import Mathlib.RingTheory.Finiteness.Small
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop

/-!
# Consequences of the Artin–Rees lemma for `I`-adic filtrations

Mathlib's Artin–Rees lemma, `Ideal.exists_pow_inf_eq_pow_smul`, compares the `I`-adic filtration
of a module with the filtration it induces on a submodule. This file draws three consequences that
the adic theory uses: lifting through a surjection with control on the filtration, the
Artin–Rees lemma for a finitely generated submodule of an arbitrary module, comparing the
filtration it induces on another submodule with that submodule's `I`-adic filtration, and the
comparison of `Hom` with reduction modulo powers of `I`.

Fix a submodule `N` of a finite module `M` over a noetherian ring. Then **one shift `k₀` serves
every surjection onto `N` and every depth at once**: for any module `P` and any surjection
`φ : P →ₗ[R] N`, an element of `N` lying `k₀` steps deeper than `m` in the *ambient* filtration
of `M` is the image under `φ` of something at depth `m` in `P`.

The order of quantifiers is the content. `k₀` comes from `Ideal.exists_pow_inf_eq_pow_smul`,
which mentions only `I` and `N`, so it is bound outside `P` and `φ`; a statement giving a
constant only after the surjection is fixed would be strictly weaker and would not compose.

The shift is what makes the statement useful and what makes it non-trivial. Membership in
`I ^ n • ⊤` is measured in `M`, while a lift is constrained by the filtration `N` inherits, and
those two differ; Artin–Rees is exactly the input that bounds the discrepancy by a constant
independent of `n`. Without the shift the statement is false in general.

For finite modules `M` and `N` over a noetherian ring, the comparison maps
`Hom(M, N) / I ^ n Hom(M, N) → Hom(M, N / I ^ n N)` need not be injective or surjective, but their
kernels and cokernels form pro-zero towers, with one shift `k` for every level. For `R = ℤ`,
`I = (2)`, `M = ℤ / 2` and `N = ℤ`, the source is zero while the target `Hom(ℤ / 2, ℤ / 2ⁿ)` is
`ℤ / 2` for `n ≥ 1`, with zero transition maps. The cokernel half says that a map
`M → N / I ^ (n + k) N`, reduced modulo `I ^ n N`, lifts to a map `M → N`. For an `R`-algebra
`M = S` and `N = R`, it turns an `R`-linear retraction of `R / I ^ (n + k) → S / I ^ (n + k) S`
into an `R`-linear map `S → R` that is a retraction modulo `I ^ n`.

Nothing here is topological or adic-space-specific — it is filtration algebra over an arbitrary
commutative noetherian ring — so it sits beside Mathlib's own Artin–Rees material rather than in
the Huber development that consumes it.

The last section isolates the conclusion of the Artin–Rees lemma as a property of an ideal,
`Ideal.IsArtinRees`: for every inclusion `M ⊆ N` of finitely generated modules, the `I`-adic
topology of `N` induces the `I`-adic topology of `M`. Every ideal of a noetherian ring has it, and
it replaces noetherianity in coherence arguments over non-noetherian rings (Bhatt–Morrow–Scholze,
Lemma 3.27).

## Main definitions

* `Ideal.IsArtinRees I`: the Artin–Rees property of the ideal `I`.

## Main results

* `TauCeti.ArtinRees.exists_controlled_lift`: there is a shift depending only on `I` and the
  submodule — quantified before the surjection — for which every surjection onto that submodule
  admits lifts with control on the `I`-adic filtration.
* `Ideal.exists_pow_add_smul_inf_eq_pow_smul`: for `N₀` finitely generated and a submodule `L`,
  one shift `k` gives `I ^ (n + k) • N₀ ⊓ L = I ^ n • (I ^ k • N₀ ⊓ L)` for all `n`; this is the
  form used to compare natural topologies of finite modules over Huber rings.
* `Ideal.exists_inf_pow_add_le_pow_smul`: one shift `k` gives `J ⊓ I ^ (n + k) ≤ I ^ n • J` for
  ideals `I` and `J` and all `n`, so the `I`-adic topology of `R` induces that of `J`.
* `Ideal.comap_pow_smul_top_le_of_artinRees`,
  `Ideal.isFiniteLength_quotient_smul_top_of_injective`, and
  `Ideal.length_quotient_pow_squeeze_of_exact`: Artin–Rees containment for induced filtrations,
  preservation of finite colength under injections into finite modules, and exact-sequence
  squeezing of `I`-adic truncation lengths.
* `Ideal.exists_mem_pow_smul_top_of_range_le`: there is a shift `k` such that a linear map between
  finite modules with values in `I ^ (n + k) N` lies in `I ^ n • Hom(M, N)`.
* `Ideal.exists_mkQ_comp_eq_factorPow_comp`: there is a shift `k` such that the reduction modulo
  `I ^ n N` of any linear map `M → N / I ^ (n + k) N` lifts to a linear map `M → N`.
* `Ideal.isArtinRees_of_isNoetherianRing`: every ideal of a noetherian ring has the Artin–Rees
  property.
* `Ideal.IsArtinRees.exists_pow_smul_eq_smul`: for a principal ideal `(f)` with the Artin–Rees
  property and a finitely generated `M ≤ N`, there is `c` such that `f ^ c • y ∈ M` forces
  `f ^ c • y ∈ f • M`.
* `Ideal.IsArtinRees.exists_pow_smul_mem_of_pow_smul_mem`: for a principal ideal `(f)` with the
  Artin–Rees property, a nonzerodivisor `f` on `N` and a finitely generated `M ≤ N`, the `f`-power
  torsion of `N ⧸ M` is killed by a single power of `f`.

## Provenance

Adapted from AINTLIB's `ArtinRees.controlled_lift`, branch `dev/adic-spaces`, commit `37bbdaeb`,
Apache-2.0, Chris Birkbeck, `projects/AdicSpaces/Adic spaces/ArtinReesConvergence.lean`, whose
reference is given there as Wedhorn Lemma 8.31; the citation below is that source's own
attribution. That lemma is not itself an Artin–Rees statement: in arXiv:1910.05934v1 it says
that for a noetherian complete Tate ring `A` the ring `A⟨X⟩` is faithfully flat over `A`, and
that `A⟨X⟩ / (f - X)` and `A⟨X⟩ / (1 - f X)` are flat over `A` for every `f ∈ A`.
Two generalisations:

* the source fixes the ambient module to `Fin l → R` and the source of the surjection to
  `Fin k → R`, presenting the map as `∑ j, c j • s j` for a chosen spanning family; here the
  ambient module, the source and the map are arbitrary, since the proof uses only surjectivity.
  The source's `surjMap` and its two lemmas are consequently dropped — that map is Mathlib's
  `Fintype.linearCombination`, and the image computation is `Submodule.map_smul''` composed with
  `Submodule.map_top`;
* the source takes the Artin–Rees conclusion as a hypothesis `hAR` together with the constant
  `k₀`; here both come from `Ideal.exists_pow_inf_eq_pow_smul`, so no caller has to supply them.

One declaration is not ported: the source's `pi_smul_top_component`, which has no consumer.

## References

* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212 (2018),
  Lemma 5.3 (the pro-isomorphism comparing `Hom` with reduction modulo powers of `I`).
* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), §3.4, Lemma 3.27 (the Artin–Rees property of an ideal).
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Lemma 8.31 (flatness of
  `A⟨X⟩`; cited by the AINTLIB source).
* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `37bbdaeb`, `projects/AdicSpaces/Adic spaces/ArtinReesConvergence.lean`.
-/

public section

namespace TauCeti.ArtinRees

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Artin–Rees controlled lift.** For an ideal `I` and a submodule `N` of a finite module over a
noetherian ring there is a shift `k₀` — depending on `I` and `N` alone, so independent of both
the depth and the surjection — such that for every surjection `φ` onto `N`, every `v : N` whose
image in `M` lies in `I ^ (m + k₀) • ⊤` has a `φ`-preimage in `I ^ m • ⊤`. -/
theorem exists_controlled_lift [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R)
    (N : Submodule R M) :
    ∃ k₀ : ℕ, ∀ {P : Type*} [AddCommGroup P] [Module R P] (φ : P →ₗ[R] N),
      Function.Surjective φ → ∀ (m : ℕ) (v : N),
        (v : M) ∈ (I ^ (m + k₀) • ⊤ : Submodule R M) →
          ∃ c ∈ (I ^ m • ⊤ : Submodule R P), φ c = v := by
  obtain ⟨k₀, hAR⟩ := I.exists_pow_inf_eq_pow_smul N
  refine ⟨k₀, fun {P} _ _ φ hφ m v hv ↦ ?_⟩
  -- Artin–Rees turns ambient depth `m + k₀` into depth `m` for the filtration induced on `N`
  have hv_inf : (v : M) ∈ I ^ (m + k₀) • ⊤ ⊓ N := ⟨hv, v.prop⟩
  rw [hAR (m + k₀) (Nat.le_add_left k₀ m), Nat.add_sub_cancel] at hv_inf
  have hv_smul_N : (v : M) ∈ I ^ m • N := (Submodule.smul_mono le_rfl inf_le_right) hv_inf
  have hv_top : v ∈ (I ^ m • ⊤ : Submodule R N) :=
    (Submodule.mem_smul_top_iff (I ^ m) N v).mpr hv_smul_N
  -- a surjection carries `I ^ m • ⊤` onto `I ^ m • ⊤`, so the lift can be taken at depth `m`
  have hmap : (I ^ m • ⊤ : Submodule R P).map φ = (I ^ m • ⊤ : Submodule R N) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hφ]
  rw [← hmap] at hv_top
  exact Submodule.mem_map.mp hv_top

end TauCeti.ArtinRees

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

namespace Ideal

/-- **Artin–Rees for a finitely generated submodule.** If `N₀` is a finitely generated submodule
over a noetherian ring and `L` is any submodule, there is a shift `k`, depending on `I`, `N₀`
and `L`, such that `I ^ (n + k) • N₀ ⊓ L` equals `I ^ n • (I ^ k • N₀ ⊓ L)` for every `n`.
The ambient module need not be finite: only `N₀` is, so Mathlib's
`Ideal.exists_pow_inf_eq_pow_smul` is applied inside `N₀`.
In particular `I ^ (n + k) • N₀ ⊓ L ≤ I ^ n • L`; when `L ≤ N₀`, this shows that the
filtration `N₀` induces on `L` is cofinal in the `I`-adic filtration of `L`. -/
theorem exists_pow_add_smul_inf_eq_pow_smul [IsNoetherianRing R] (I : Ideal R)
    {N₀ : Submodule R M} (hN₀ : N₀.FG) (L : Submodule R M) :
    ∃ k : ℕ, ∀ n : ℕ, I ^ (n + k) • N₀ ⊓ L = I ^ n • (I ^ k • N₀ ⊓ L) := by
  have : Module.Finite R N₀ := Module.Finite.iff_fg.mpr hN₀
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (L.comap N₀.subtype)
  refine ⟨k, fun n ↦ ?_⟩
  -- Artin–Rees inside `N₀`, transported to `M` along the inclusion `N₀ → M`.
  have h := congrArg (Submodule.map N₀.subtype) (hk (n + k) (Nat.le_add_left k n))
  rwa [Submodule.map_subtype_smul_top_inf_comap, Nat.add_sub_cancel, Submodule.map_smul'',
    Submodule.map_subtype_smul_top_inf_comap] at h

/-- **Artin–Rees for an ideal.** For ideals `I` and `J` of a noetherian ring there is a shift `k`
such that `J ⊓ I ^ (n + k) ≤ I ^ n • J` for every `n`: the `I`-adic topology of `R` induces the
`I`-adic topology of `J`. -/
theorem exists_inf_pow_add_le_pow_smul [IsNoetherianRing R] (I J : Ideal R) :
    ∃ k : ℕ, ∀ n : ℕ, J ⊓ I ^ (n + k) ≤ I ^ n • J := by
  obtain ⟨k, hk⟩ := I.exists_pow_add_smul_inf_eq_pow_smul (IsNoetherian.noetherian ⊤) J
  refine ⟨k, fun n ↦ ?_⟩
  -- `J ⊓ I ^ (n + k) = I ^ n • (I ^ k ⊓ J) ≤ I ^ n • J`.
  have h := hk n
  rw [smul_eq_mul, Ideal.mul_top] at h
  rw [inf_comm, h]
  exact Submodule.smul_mono le_rfl inf_le_right

section Hom

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- **Artin–Rees for `Hom`, kernel half.** For finite modules `M` and `N` over a noetherian ring
there is a shift `k` such that, for every `n`, a linear map `M → N` with values in `I ^ (n + k) N`
lies in `I ^ n • Hom(M, N)`. So the kernels of the comparison maps
`Hom(M, N) / I ^ n Hom(M, N) → Hom(M, N / I ^ n N)` form a pro-zero tower. -/
theorem exists_mem_pow_smul_top_of_range_le [IsNoetherianRing R] [Module.Finite R M]
    [Module.Finite R N] (I : Ideal R) :
    ∃ k : ℕ, ∀ (n : ℕ) (f : M →ₗ[R] N), LinearMap.range f ≤ I ^ (n + k) • ⊤ →
      f ∈ I ^ n • (⊤ : Submodule R (M →ₗ[R] N)) := by
  -- Restriction along a surjection `Rᵇ → M` embeds `Hom(M, N)` into the finite module `Hom(Rᵇ, N)`.
  obtain ⟨b, π, hπ⟩ := Module.Finite.exists_fin' R M
  let Ψ : (M →ₗ[R] N) →ₗ[R] (Fin b → R) →ₗ[R] N := LinearMap.lcomp R N π
  obtain ⟨k, hk⟩ := TauCeti.ArtinRees.exists_controlled_lift I (LinearMap.range Ψ)
  refine ⟨k, fun n f hf ↦ ?_⟩
  have hΨf : Ψ f ∈ (I ^ (n + k) • ⊤ : Submodule R ((Fin b → R) →ₗ[R] N)) :=
    (Pi.basisFun R (Fin b)).mem_smul_top_linearMap_iff.mpr fun _ ↦ by
      simpa only [Ψ, LinearMap.lcomp_apply] using hf (LinearMap.mem_range_self f _)
  -- The controlled lift through `Hom(M, N) → range Ψ` gives `g ∈ I ^ n • ⊤` with `Ψ g = Ψ f`.
  obtain ⟨g, hg, hgf⟩ := hk Ψ.rangeRestrict (LinearMap.surjective_rangeRestrict Ψ) n
    ⟨Ψ f, f, rfl⟩ hΨf
  -- `Ψ` is injective because `π` is surjective.
  have hgf' : g ∘ₗ π = f ∘ₗ π := by
    simpa only [Ψ, LinearMap.codRestrict_apply, LinearMap.lcomp_apply'] using
      congrArg Subtype.val hgf
  exact (LinearMap.cancel_right hπ).mp hgf' ▸ hg

/-- **Artin–Rees for `Hom`, cokernel half.** For finite modules `M` and `N` over a noetherian ring
there is a shift `k` such that, for every `n`, the reduction modulo `I ^ n N` of a linear map
`M → N / I ^ (n + k) N` lifts to a linear map `M → N`. So the cokernels of the comparison maps
`Hom(M, N) / I ^ n Hom(M, N) → Hom(M, N / I ^ n N)` form a pro-zero tower. -/
theorem exists_mkQ_comp_eq_factorPow_comp [IsNoetherianRing R] [Module.Finite R M]
    [Module.Finite R N] (I : Ideal R) :
    ∃ k : ℕ, ∀ (n : ℕ) (g : M →ₗ[R] N ⧸ (I ^ (n + k) • ⊤ : Submodule R N)),
      ∃ f : M →ₗ[R] N, (I ^ n • ⊤ : Submodule R N).mkQ ∘ₗ f =
        Submodule.factorPow I N (Nat.le_add_right n k) ∘ₗ g := by
  -- Present `M` as `Rᵃ → Rᵇ → M → 0`, with `κ` spanning the kernel of `π`.
  obtain ⟨b, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨a, κ, hκ⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker π))
  let K : (Fin a → R) →ₗ[R] Fin b → R := Fintype.linearCombination R κ
  have hK : LinearMap.range K = LinearMap.ker π := by
    rw [Fintype.range_linearCombination, hκ]
  -- Restriction along `K` sends `Hom(Rᵇ, N)` to the finite module `Hom(Rᵃ, N)`.
  let Φ : ((Fin b → R) →ₗ[R] N) →ₗ[R] (Fin a → R) →ₗ[R] N := LinearMap.lcomp R N K
  obtain ⟨k, hk⟩ := TauCeti.ArtinRees.exists_controlled_lift I (LinearMap.range Φ)
  refine ⟨k, fun n g ↦ ?_⟩
  -- Lift `g ∘ π` to `h : Rᵇ → N`; then `h ∘ K` has values in `I ^ (n + k) N`.
  choose h₀ hh₀ using fun j ↦ Submodule.Quotient.mk_surjective _ (g (π (Pi.single j 1)))
  let h := (Pi.basisFun R (Fin b)).constr R h₀
  have hgh : (I ^ (n + k) • ⊤ : Submodule R N).mkQ ∘ₗ h = g ∘ₗ π := by
    ext j
    simp [h, hh₀]
  have hΦh : (Φ h : (Fin a → R) →ₗ[R] N) ∈ (I ^ (n + k) • ⊤ : Submodule R _) := by
    refine (Pi.basisFun R (Fin a)).mem_smul_top_linearMap_iff.mpr fun t ↦ ?_
    have hKt : π (K (Pi.single t 1)) = 0 := by
      rw [← LinearMap.mem_ker, ← hK]
      exact LinearMap.mem_range_self K _
    have := LinearMap.congr_fun hgh (K (Pi.basisFun R (Fin a) t))
    simpa [Φ, hKt, Submodule.Quotient.mk_eq_zero] using this
  -- Artin–Rees corrects `h` by some `c ∈ I ^ n • Hom(Rᵇ, N)` to a map killing `range K = ker π`.
  obtain ⟨c, hc, hΦc⟩ := hk (Φ.rangeRestrict) (LinearMap.surjective_rangeRestrict Φ) n
    ⟨Φ h, h, rfl⟩ hΦh
  have hker : LinearMap.ker π ≤ LinearMap.ker (h - c) := by
    rw [← hK, LinearMap.range_le_ker_iff]
    have : Φ c = Φ h := congrArg Subtype.val hΦc
    simpa [Φ, LinearMap.sub_comp, sub_eq_zero, LinearMap.lcomp_apply'] using this.symm
  -- The corrected map factors through `π`, and agrees with `h` modulo `I ^ n N`.
  refine ⟨π.liftOfSurjective hπ ⟨h - c, hker⟩, (LinearMap.cancel_right hπ).mp ?_⟩
  refine LinearMap.ext fun x ↦ ?_
  have hgx := LinearMap.congr_fun hgh x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at hgx
  simp [← hgx, (Submodule.Quotient.mk_eq_zero _).mpr
    (LinearMap.apply_mem_smul_top_of_mem_smul_top hc x)]

end Hom

section Length

/-- Given an Artin–Rees shift `k` for `I` and `N : Submodule R M`, for every `m ≥ k` the
preimage of `I ^ m M` in `N` is contained in `I ^ (m - k) N`. -/
theorem comap_pow_smul_top_le_of_artinRees (I : Ideal R) (N : Submodule R M) {k : ℕ}
    (hk : ∀ m ≥ k, I ^ m • (⊤ : Submodule R M) ⊓ N =
      I ^ (m - k) • (I ^ k • (⊤ : Submodule R M) ⊓ N))
    {m : ℕ} (hm : k ≤ m) :
    (I ^ m • (⊤ : Submodule R M)).comap N.subtype ≤ I ^ (m - k) • (⊤ : Submodule R N) := by
  intro x hx
  have hinf : (x : M) ∈ I ^ m • (⊤ : Submodule R M) ⊓ N := ⟨hx, x.property⟩
  rw [hk m hm] at hinf
  exact (Submodule.mem_smul_top_iff _ N x).mpr (Submodule.smul_mono le_rfl inf_le_right hinf)

private theorem isFiniteLength_quotient_smul_top_of_artinRees (I : Ideal R)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {f : M₁ →ₗ[R] M₂} (hf : Function.Injective f) (hI : I.FG)
    (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂))))
    {k : ℕ} (hk : ∀ m ≥ k, I ^ m • (⊤ : Submodule R M₂) ⊓ LinearMap.range f =
      I ^ (m - k) • (I ^ k • (⊤ : Submodule R M₂) ⊓ LinearMap.range f)) :
    IsFiniteLength R (M₁ ⧸ (I • (⊤ : Submodule R M₁))) := by
  let N := LinearMap.range f
  have hcomap : (I ^ (1 + k) • (⊤ : Submodule R M₂)).comap N.subtype ≤
      (I • (⊤ : Submodule R N)) := by
    simpa [Nat.add_sub_cancel, pow_one] using
      I.comap_pow_smul_top_le_of_artinRees N hk (Nat.le_add_left k 1)
  have hfin_pow : Module.length R (M₂ ⧸ (I ^ (1 + k) • (⊤ : Submodule R M₂))) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM₂ (1 + k))
  have hfin_map : Module.length R (N.map (I ^ (1 + k) • (⊤ : Submodule R M₂)).mkQ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_pow
      (Module.length_le_of_injective _ (Submodule.injective_subtype _))
  have hfin_N : Module.length R (↥N ⧸ (I • (⊤ : Submodule R N))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin_map ?_
    rw [TauCeti.length_map_mkQ]
    exact TauCeti.length_quotient_anti hcomap
  refine Module.length_ne_top_iff.mp ?_
  rwa [TauCeti.length_quotient_smul_top_congr (LinearEquiv.ofInjective f hf) I]

omit [AddCommGroup M] [Module R M] in
/-- If `f : M₁ →ₗ[R] M₂` is injective into a finite module `M₂` over a noetherian ring `R`, and
`M₂ / I M₂` has finite length, then `M₁ / I M₁` has finite length. -/
theorem isFiniteLength_quotient_smul_top_of_injective [IsNoetherianRing R] (I : Ideal R)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [Module.Finite R M₂] {f : M₁ →ₗ[R] M₂} (hf : Function.Injective f)
    (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂)))) :
    IsFiniteLength R (M₁ ⧸ (I • (⊤ : Submodule R M₁))) := by
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range f)
  exact I.isFiniteLength_quotient_smul_top_of_artinRees hf (IsNoetherian.noetherian I) hM₂ hk

omit [AddCommGroup M] [Module R M] in
/-- **Artin–Rees length squeeze for a short exact sequence.** Given `0 → M₁ →[f] M₂ →[g] M₃ → 0`
with `I` finitely generated, `M₂ / I M₂` of finite length, and an Artin–Rees shift `k` for `I`
and `range f`, the `I`-adic truncation lengths satisfy
`ℓ(M₁ / I^(n-k+1) M₁) + ℓ(M₃ / I^(n+1) M₃) ≤ ℓ(M₂ / I^(n+1) M₂)` and
`ℓ(M₂ / I^(n+1) M₂) ≤ ℓ(M₁ / I^(n+1) M₁) + ℓ(M₃ / I^(n+1) M₃)` for all `n ≥ k`. -/
theorem length_quotient_pow_squeeze_of_exact (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hI : I.FG) (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂))))
    {k : ℕ} (hk : ∀ m ≥ k, I ^ m • (⊤ : Submodule R M₂) ⊓ LinearMap.range f =
      I ^ (m - k) • (I ^ k • (⊤ : Submodule R M₂) ⊓ LinearMap.range f))
    {n : ℕ} (hnk : k ≤ n) :
    (Module.length R (M₁ ⧸ (I ^ (n - k + 1) • (⊤ : Submodule R M₁)))).toNat +
        (Module.length R (M₃ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₃)))).toNat ≤
      (Module.length R (M₂ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₂)))).toNat ∧
    (Module.length R (M₂ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₂)))).toNat ≤
      (Module.length R (M₁ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₁)))).toNat +
        (Module.length R (M₃ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₃)))).toNat := by
  have hM₁ := I.isFiniteLength_quotient_smul_top_of_artinRees hf hI hM₂ hk
  let N := LinearMap.range f
  let P := I ^ (n + 1) • (⊤ : Submodule R M₂)
  have heq := I.length_quotient_pow_exact_eq hg hex (n + 1)
  have hfin₂ : Module.length R (M₂ ⧸ P) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM₂ (n + 1))
  have hfinN : Module.length R (↥N ⧸ P.comap N.subtype) ≠ ⊤ := fun htop ↦
    hfin₂ (by rw [heq, htop, top_add])
  have hfin₃ : Module.length R (M₃ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₃))) ≠ ⊤ := fun htop ↦
    hfin₂ (by rw [heq, htop, add_top])
  have htoNat : (Module.length R (M₂ ⧸ P)).toNat =
      (Module.length R (↥N ⧸ P.comap N.subtype)).toNat +
        (Module.length R (M₃ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₃)))).toNat := by
    rw [heq, ENat.toNat_add hfinN hfin₃]
  have hlow : (Module.length R (M₁ ⧸ (I ^ (n - k + 1) • (⊤ : Submodule R M₁)))).toNat ≤
      (Module.length R (↥N ⧸ P.comap N.subtype)).toNat := by
    have hcomap : P.comap N.subtype ≤ I ^ (n - k + 1) • (⊤ : Submodule R N) := by
      simpa [show n + 1 - k = n - k + 1 by omega] using
        I.comap_pow_smul_top_le_of_artinRees N hk (by omega : k ≤ n + 1)
    rw [TauCeti.length_quotient_smul_top_congr (LinearEquiv.ofInjective f hf) (I ^ (n - k + 1))]
    exact ENat.toNat_le_toNat (TauCeti.length_quotient_anti hcomap) hfinN
  have hupp : (Module.length R (↥N ⧸ P.comap N.subtype)).toNat ≤
      (Module.length R (M₁ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₁)))).toNat := by
    have hfin₁ : Module.length R (M₁ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₁))) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM₁ (n + 1))
    rw [TauCeti.length_quotient_smul_top_congr
      (LinearEquiv.ofInjective f hf) (I ^ (n + 1))] at hfin₁ ⊢
    exact ENat.toNat_le_toNat
      (TauCeti.length_quotient_anti (Submodule.smul_top_le_comap_smul_top (I ^ (n + 1)) N.subtype))
      hfin₁
  exact ⟨htoNat ▸ Nat.add_le_add_right hlow _, htoNat ▸ Nat.add_le_add_right hupp _⟩

end Length

end Ideal

/-! ### The Artin–Rees property of an ideal -/

section IsArtinRees

universe u v

variable {R : Type u} [CommRing R]

namespace Ideal

/-- An ideal `I` of `R` has the *Artin–Rees property* if for every finitely generated submodule
`M` of a finitely generated `R`-module `N`, the `I`-adic topology of `N` induces the `I`-adic
topology of `M`: for every `n` there is `c` with `I ^ c • N ∩ M ≤ I ^ n • M`. -/
def IsArtinRees (I : Ideal R) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] (M : Submodule R N), M.FG →
    ∀ n : ℕ, ∃ c : ℕ, I ^ c • ⊤ ⊓ M ≤ I ^ n • M

/-- Unfolds `Ideal.IsArtinRees`; use it to establish the property from another module. -/
theorem isArtinRees_iff (I : Ideal R) :
    I.IsArtinRees ↔ ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
      (M : Submodule R N), M.FG → ∀ n : ℕ, ∃ c : ℕ, I ^ c • ⊤ ⊓ M ≤ I ^ n • M :=
  Iff.rfl

/-- If `I` has the Artin–Rees property, then for every finitely generated submodule `M` of a
finitely generated module `N` and every `n` there is `c` with `I ^ c • N ∩ M ≤ I ^ n • M`. -/
theorem IsArtinRees.exists_pow_smul_inf_le {I : Ideal R} (hI : I.IsArtinRees) {N : Type v}
    [AddCommGroup N] [Module R N] [Module.Finite R N] {M : Submodule R N} (hM : M.FG) (n : ℕ) :
    ∃ c : ℕ, I ^ c • ⊤ ⊓ M ≤ I ^ n • M := by
  -- Transport to a module in the universe of `R`, along `Shrink.{u} N ≃ₗ[R] N`.
  have : Small.{u} N := Module.Finite.small.{u} R N
  let e := Shrink.linearEquiv.{u} R N
  obtain ⟨c, hc⟩ := (isArtinRees_iff I).mp hI (Shrink.{u} N) (M.comap e.toLinearMap)
    (by rw [Submodule.comap_equiv_eq_map_symm]; exact hM.map _) n
  refine ⟨c, ?_⟩
  simpa [Submodule.map_inf _ e.injective, Submodule.map_smul'',
    Submodule.map_comap_eq_of_surjective e.surjective] using
    Submodule.map_mono (f := e.toLinearMap) hc

/-- **Artin–Rees lemma**: every ideal of a noetherian ring has the Artin–Rees property. -/
theorem isArtinRees_of_isNoetherianRing [IsNoetherianRing R] (I : Ideal R) : I.IsArtinRees := by
  refine (isArtinRees_iff I).mpr fun N _ _ _ M _ n ↦ ?_
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul M
  refine ⟨n + k, ?_⟩
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel]
  exact smul_mono_right _ inf_le_right

/-- The Artin–Rees property of a principal ideal `(f)`: for every finitely generated submodule `M`
of a finitely generated module `N` there is `c` such that whenever `f ^ c • y ∈ M`, already
`f ^ c • y = f • z` for some `z ∈ M`. -/
theorem IsArtinRees.exists_pow_smul_eq_smul {f : R} (hf : (span {f}).IsArtinRees) {N : Type v}
    [AddCommGroup N] [Module R N] [Module.Finite R N] {M : Submodule R N} (hM : M.FG) :
    ∃ c : ℕ, ∀ y : N, f ^ c • y ∈ M → ∃ z ∈ M, f ^ c • y = f • z := by
  obtain ⟨c, hc⟩ := hf.exists_pow_smul_inf_le hM 1
  refine ⟨c, fun y hy ↦ ?_⟩
  have hmem : f ^ c • y ∈ span {f} ^ c • (⊤ : Submodule R N) ⊓ M := by
    refine ⟨?_, hy⟩
    rw [span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  have h := hc hmem
  rw [pow_one, Submodule.ideal_span_singleton_smul] at h
  obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
  exact ⟨z, hz, hzy.symm⟩

/-- If the principal ideal `(f)` has the Artin–Rees property, `f` is a nonzerodivisor on a finitely
generated module `N` and `M ≤ N` is finitely generated, then the `f`-power torsion of `N ⧸ M` is
killed by a single power `f ^ c`: whenever `f ^ k • y ∈ M`, already `f ^ c • y ∈ M`. -/
theorem IsArtinRees.exists_pow_smul_mem_of_pow_smul_mem {f : R} (hf : (span {f}).IsArtinRees)
    {N : Type v} [AddCommGroup N] [Module R N] [Module.Finite R N] (hreg : IsSMulRegular N f)
    {M : Submodule R N} (hM : M.FG) :
    ∃ c : ℕ, ∀ (y : N) (k : ℕ), f ^ k • y ∈ M → f ^ c • y ∈ M := by
  obtain ⟨c, hc⟩ := hf.exists_pow_smul_eq_smul hM
  -- Induction on the excess `k` in `f ^ (k + c) • y ∈ M`.
  have key (y : N) (k : ℕ) (hy : f ^ (k + c) • y ∈ M) : f ^ c • y ∈ M := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      refine ih ?_
      obtain ⟨z, hz, hzy⟩ := hc (f ^ (k + 1) • y) (by rwa [smul_smul, ← pow_add, add_comm c])
      convert hz using 1
      -- Cancel the nonzerodivisor `f` from `f • (f ^ (k + c) • y) = f • z`.
      apply hreg
      simp only [← hzy, smul_smul, ← pow_succ', ← pow_add]
      ring_nf
  refine ⟨c, fun y k hy ↦ key y k ?_⟩
  rw [add_comm, pow_add, mul_smul]
  exact M.smul_mem _ hy

end Ideal

end IsArtinRees

end
