/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Residual
public import TauCeti.RepresentationTheory.Polarization
public import TauCeti.RepresentationTheory.ResiduallyDisjoint
import TauCeti.LinearAlgebra.BilinearForm.Flip

/-!
# The Skinner–Urban lattice datum

Skinner and Urban construct Galois extensions from a congruence between a representation `σ` and
a sum `χ' ⊕ ρ ⊕ χ` of a character, a middle constituent and the companion character. The input
of their lattice construction (Skinner–Urban, §4.2.3) consists of

* an index-two pair `G ⊆ H = G ⋊ {1, c}` of groups, a local coefficient ring `A`, a local
  `A`-algebra `R` and an `R`-algebra `S` (in the applications `A` is a complete discrete valuation
  ring with fraction field `F`, `R` is a local reduced finite flat `A`-algebra with the same residue
  field, and `S = R ⊗_A F`);
* (1) a character `ν : H → Aˣ`;
* (2) a character `χ : G → Aˣ` whose reduction differs from that of its companion
  `χ' = ν χ⁻ᶜ` (`TauCeti.companionCharacter`);
* (3) a representation `ρ` of `G` on a finite free `A`-module `V`, with a perfect
  `ν`-polarization (so `ρᶜ ≅ ρ^∨ ⊗ ν`), absolutely irreducible reduction, and residually disjoint
  from `χ` and from `χ'`;
* (4) a representation `σ` of `G` on `M ≅ S^{n+2}`, `n` the rank of `V`, with a perfect
  `ν`-polarization, traces in `R ⊆ S` and finitely generated `R`-spans of its orbits;
* (5) a proper ideal `I` of `R` whose contraction `J = A ∩ I` is nonzero, with `A / J ≅ R / I`,
  such that `tr σ ≡ χ' + tr ρ + χ` modulo `I`.

`TauCeti.IsSkinnerUrbanDatum` records these conditions, and
`TauCeti.IsPolarizedSkinnerUrbanDatum` adds the compatibility `Φᵗ = -ν(c) Φ` of `ν` with the
polarization `Φ` of `ρ` used in Skinner–Urban §4.5.5.

From the datum one obtains the projectors of the residual decomposition: elements of `A[G]`
acting as the identity on one of `χ'`, `ρ`, `χ` and as zero on the other two (Skinner–Urban,
Lemma 4.1.3). The middle rank `n` is positive. Since the reduction of `ρ` is absolutely
irreducible, every endomorphism commuting with `ρ` is a scalar. This is the hypothesis under which
`Representation.IsPolarization.exists_eq_smul_of_isIntertwiningMap` and
`Representation.IsPolarization.flip_eq_or_flip_eq_neg` show that the polarization of `ρ` is unique
up to a scalar and symmetric or skew-symmetric; here it shows that the compatibility of `ν` with
the polarization does not depend on its choice. Finally, the conditions are invariant under
equivalences of the representations `ρ` and `σ`.

## Conventions

As in `TauCeti.RepresentationTheory.Polarization`, `ρᶜ` is precomposition with
`MulAut.conjNormal c`. The index-two semidirect structure `H = G ⋊ {1, c}` (in particular
`c * c = 1`) and the hypotheses on `A`, `R` and `S` listed above are ambient assumptions, not part
of the datum: the datum only asks that `G` be normal in `H`, that `c ∈ H`, and that `R → S` be
injective, and the results below hold for any local `A`. Residual disjointness is that of
`Representation.IsResiduallyDisjoint`, which uses the monic characteristic polynomial.

## Main definitions

* `TauCeti.IsSkinnerUrbanDatum`: the conditions (1)–(5) of Skinner–Urban §4.2.3.
* `TauCeti.IsPolarizedSkinnerUrbanDatum`: a datum with `ν` compatible with the polarization of
  `ρ`.

## Main results

* `TauCeti.IsSkinnerUrbanDatum.exists_asAlgebraHom_middle`,
  `TauCeti.IsSkinnerUrbanDatum.exists_asAlgebraHom_character` and
  `TauCeti.IsSkinnerUrbanDatum.exists_asAlgebraHom_companionCharacter`: the projectors onto the
  three residual constituents.
* `TauCeti.IsSkinnerUrbanDatum.finrank_pos`: the middle rank is positive.
* `TauCeti.IsSkinnerUrbanDatum.sub_mem_of_algebraMap_eq_trace`: the trace congruence
  `tr σ ≡ χ' + tr ρ + χ` modulo `I`.
* `TauCeti.IsSkinnerUrbanDatum.exists_algebraMap_eq_trace_asAlgebraHom_and_sub_mem`: the trace
  congruence for elements of the group algebra, acting through any monoid homomorphism to `G`.
* `TauCeti.IsSkinnerUrbanDatum.algebraMap_intertwiningMap_surjective`: the endomorphisms
  commuting with `ρ` are scalars.
* `TauCeti.isPolarizedSkinnerUrbanDatum_iff`: compatibility may be tested on any perfect
  polarization of `ρ`.
* `TauCeti.IsSkinnerUrbanDatum.congr` and `TauCeti.IsPolarizedSkinnerUrbanDatum.congr`: transport
  of the datum and of a `ν`-polarized datum along equivalences of `ρ` and `σ`.

## References

* C. Skinner, E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014),
  §4.1.2, Lemma 4.1.3, §4.2.2 and §4.2.3.
* X. Wan, *The Iwasawa main conjecture for Hilbert modular forms*, Forum Math. Sigma 3 (2015),
  §9.2.1.
-/

public section

open IsLocalRing Representation
open LinearMap (BilinForm)

namespace TauCeti

variable {H : Type*} [Group H] {G : Subgroup H} [G.Normal]
  {A R S : Type*} [CommRing A] [IsLocalRing A] [CommRing R] [CommRing S] [Algebra A R]
  [Algebra R S]
  {V M : Type*} [AddCommGroup V] [Module A V] [Module.Free A V] [Module.Finite A V]
  [AddCommGroup M] [Module S M] [Module R M]

/-- The conditions (1)–(5) of Skinner–Urban §4.2.3 on a **lattice datum**
`(ν, χ, ρ, σ, I)` for the normal subgroup `G` of `H` and `c ∈ H`: the reduction of the character
`χ` differs from that of its companion `χ' = ν χ⁻ᶜ`; the representation `ρ` on the finite free
`A`-module `V` has a perfect `ν`-polarization, absolutely irreducible reduction, and is residually
disjoint from `χ` and from `χ'`; the representation `σ` on `M ≅ S^{n+2}` (`n` the rank of `V`)
has a perfect `ν`-polarization, traces in the subring `R` of `S` and finitely generated `R`-spans
of orbits; and `I` is a proper ideal of `R` with nonzero contraction `J` to `A`, with
`A / J ≅ R / I`, such that the traces of `σ` are congruent to `χ' + tr ρ + χ` modulo `I`. -/
structure IsSkinnerUrbanDatum [IsScalarTower R S M] (c : H) (ν : H →* Aˣ) (χ : G →* Aˣ)
    (ρ : Representation A G V) (σ : Representation S G M) (I : Ideal R) : Prop where
  /-- (2) The reductions of `χ` and of its companion `χ' = ν χ⁻ᶜ` differ. -/
  exists_residue_ne : ∃ g, residue A (χ g) ≠ residue A (companionCharacter c ν χ g)
  /-- (3) `ρ` has a perfect `ν`-polarization, so `ρᶜ ≅ ρ^∨ ⊗ ν`. -/
  exists_isPolarization_rho :
    ∃ Φ : BilinForm A V, ρ.IsPolarization c ν Φ ∧ Function.Surjective Φ.flip
  /-- (3) The reduction of `ρ` is absolutely irreducible. -/
  isAbsolutelyIrreducible_baseChange : (ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible
  /-- (3) `ρ` is residually disjoint from `χ`. -/
  isResiduallyDisjoint_ofLinearCharacter : ρ.IsResiduallyDisjoint (ofLinearCharacter χ)
  /-- (3) `ρ` is residually disjoint from the companion `χ'`. -/
  isResiduallyDisjoint_companionCharacter :
    ρ.IsResiduallyDisjoint (ofLinearCharacter (companionCharacter c ν χ))
  /-- (4) `R` is a subring of `S`, so the traces of `σ` determine their elements of `R` (in
  Skinner–Urban, `S = R ⊗_A F` with `R` flat over `A`). -/
  algebraMap_injective : Function.Injective (algebraMap R S)
  /-- (4) `M` is free of rank `n + 2` over `S`, where `n` is the rank of `V`. -/
  nonempty_linearEquiv : Nonempty (M ≃ₗ[S] (Fin (Module.finrank A V + 2) → S))
  /-- (4) `σ` has a perfect `ν`-polarization, so `σᶜ ≅ σ^∨ ⊗ ν`. -/
  exists_isPolarization_sigma : ∃ Φ : BilinForm S M,
    σ.IsPolarization c
      ((Units.map ((algebraMap R S).comp (algebraMap A R)).toMonoidHom).comp ν) Φ ∧
      Function.Surjective Φ.flip
  /-- (4) The `R`-span of every orbit of `σ` is finitely generated. -/
  fg_span_range (v : M) : (Submodule.span R (Set.range fun g ↦ σ g v)).FG
  /-- (5) `I` is proper. -/
  ne_top : I ≠ ⊤
  /-- (5) The contraction `J = A ∩ I` is nonzero. -/
  comap_ne_bot : I.comap (algebraMap A R) ≠ ⊥
  /-- (5) `A` maps onto `R / I`, so that `A / J ≅ R / I`. -/
  quotientMk_comp_algebraMap_surjective :
    Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap A R))
  /-- (5) The traces of `σ` lie in `R` and are congruent to `χ' + tr ρ + χ` modulo `I`. -/
  exists_algebraMap_eq_trace_and_sub_mem (g : G) :
    ∃ t : R, algebraMap R S t = LinearMap.trace S M (σ g) ∧
      t - algebraMap A R (companionCharacter c ν χ g + LinearMap.trace A V (ρ g) + χ g) ∈ I

/-- A lattice datum is **`ν`-polarized** when `ν` is compatible with the polarization of `ρ`:
some perfect `ν`-polarization `Φ` of `ρ` satisfies `Φᵗ = -ν(c) Φ` (Skinner–Urban, §4.2.2 and
§4.5.5). By `TauCeti.IsPolarizedSkinnerUrbanDatum.flip_eq_neg_smul`, every perfect
`ν`-polarization of `ρ` then satisfies it. -/
structure IsPolarizedSkinnerUrbanDatum [IsScalarTower R S M] (c : H) (ν : H →* Aˣ) (χ : G →* Aˣ)
    (ρ : Representation A G V) (σ : Representation S G M) (I : Ideal R) : Prop
    extends IsSkinnerUrbanDatum c ν χ ρ σ I where
  /-- Some perfect `ν`-polarization `Φ` of `ρ` satisfies `Φᵗ = -ν(c) Φ`. -/
  exists_flip_eq_neg_smul : ∃ Φ : BilinForm A V, ρ.IsPolarization c ν Φ ∧
    Function.Surjective Φ.flip ∧ Φ.flip = -(ν c : A) • Φ

variable [IsScalarTower R S M]

namespace IsSkinnerUrbanDatum

variable {c : H} {ν : H →* Aˣ} {χ : G →* Aˣ} {ρ : Representation A G V}
  {σ : Representation S G M} {I : Ideal R}

/-- The lines of `χ` and of its companion `χ'` are residually disjoint. -/
theorem isResiduallyDisjoint_ofLinearCharacter_companionCharacter
    (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    (ofLinearCharacter χ).IsResiduallyDisjoint (ofLinearCharacter (companionCharacter c ν χ)) :=
  isResiduallyDisjoint_ofLinearCharacter_iff.2 h.exists_residue_ne

/-- **The projector onto the middle constituent** (Skinner–Urban, Lemma 4.1.3): some `e ∈ A[G]`
acts as the identity on `ρ` and as zero on `χ` and on `χ'`. -/
theorem exists_asAlgebraHom_middle (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    ∃ e : MonoidAlgebra A G, ρ.asAlgebraHom e = 1 ∧
      (ofLinearCharacter χ).asAlgebraHom e = 0 ∧
      (ofLinearCharacter (companionCharacter c ν χ)).asAlgebraHom e = 0 :=
  h.isResiduallyDisjoint_ofLinearCharacter.exists_asAlgebraHom_of_isResiduallyDisjoint
    h.isResiduallyDisjoint_companionCharacter

/-- **The projector onto the line of `χ`** (Skinner–Urban, Lemma 4.1.3): some `e ∈ A[G]` acts as
the identity on `χ` and as zero on `ρ` and on `χ'`. -/
theorem exists_asAlgebraHom_character (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    ∃ e : MonoidAlgebra A G, (ofLinearCharacter χ).asAlgebraHom e = 1 ∧
      ρ.asAlgebraHom e = 0 ∧
      (ofLinearCharacter (companionCharacter c ν χ)).asAlgebraHom e = 0 :=
  h.isResiduallyDisjoint_ofLinearCharacter.symm.exists_asAlgebraHom_of_isResiduallyDisjoint
    h.isResiduallyDisjoint_ofLinearCharacter_companionCharacter

/-- **The projector onto the line of the companion `χ'`** (Skinner–Urban, Lemma 4.1.3): some
`e ∈ A[G]` acts as the identity on `χ'` and as zero on `ρ` and on `χ`. -/
theorem exists_asAlgebraHom_companionCharacter (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    ∃ e : MonoidAlgebra A G, (ofLinearCharacter (companionCharacter c ν χ)).asAlgebraHom e = 1 ∧
      ρ.asAlgebraHom e = 0 ∧ (ofLinearCharacter χ).asAlgebraHom e = 0 :=
  h.isResiduallyDisjoint_companionCharacter.symm.exists_asAlgebraHom_of_isResiduallyDisjoint
    h.isResiduallyDisjoint_ofLinearCharacter_companionCharacter.symm

/-- **The middle rank is positive**: the reduction of `ρ` is absolutely irreducible, so `V ≠ 0`.
In particular a pair of characters alone is never a lattice datum. -/
theorem finrank_pos (h : IsSkinnerUrbanDatum c ν χ ρ σ I) : 0 < Module.finrank A V := by
  have := h.isAbsolutelyIrreducible_baseChange.finrank_pos
  rwa [Module.finrank_baseChange] at this

/-- The module of the middle constituent is nonzero. -/
theorem nontrivial (h : IsSkinnerUrbanDatum c ν χ ρ σ I) : Nontrivial V :=
  Module.nontrivial_of_finrank_pos h.finrank_pos

/-- The traces of `σ` lie in `R`. -/
theorem trace_mem_range (h : IsSkinnerUrbanDatum c ν χ ρ σ I) (g : G) :
    LinearMap.trace S M (σ g) ∈ (algebraMap R S).range :=
  let ⟨t, ht, _⟩ := h.exists_algebraMap_eq_trace_and_sub_mem g
  ⟨t, ht⟩

/-- **The trace congruence** `tr σ ≡ χ' + tr ρ + χ` modulo `I`: every element of `R` mapping to a
trace of `σ` is congruent to `χ' + tr ρ + χ` modulo `I`. -/
theorem sub_mem_of_algebraMap_eq_trace (h : IsSkinnerUrbanDatum c ν χ ρ σ I) {g : G} {t : R}
    (ht : algebraMap R S t = LinearMap.trace S M (σ g)) :
    t - algebraMap A R (companionCharacter c ν χ g + LinearMap.trace A V (ρ g) + χ g) ∈ I := by
  obtain ⟨t', ht', hI⟩ := h.exists_algebraMap_eq_trace_and_sub_mem g
  rwa [h.algebraMap_injective (ht.trans ht'.symm)]

/-- **The trace congruence on the group algebra.** For a lattice datum, a monoid homomorphism
`f : K →* G` and `x ∈ A[K]`, the trace of `x` acting on `M` through `f` lies in `R` and is congruent
to `χ'(x) + tr(x | V) + χ(x)` modulo `I`. For `f` the identity this extends the trace congruence of
the datum from `G` to `A[G]`; for `f` the inclusion of a subgroup `D` it is the congruence on
`A[D]`. -/
theorem exists_algebraMap_eq_trace_asAlgebraHom_and_sub_mem
    (h : IsSkinnerUrbanDatum c ν χ ρ σ I) {K : Type*} [Monoid K] (f : K →* G)
    (x : MonoidAlgebra A K) :
    ∃ t : R, algebraMap R S t = LinearMap.trace S M (Representation.asAlgebraHom (σ.comp f)
        (MonoidAlgebra.mapRingHom K ((algebraMap R S).comp (algebraMap A R)) x)) ∧
      t - algebraMap A R
          (MonoidAlgebra.lift A A K ((Units.coeHom A).comp ((companionCharacter c ν χ).comp f)) x +
            LinearMap.trace A V (Representation.asAlgebraHom (ρ.comp f) x) +
            MonoidAlgebra.lift A A K ((Units.coeHom A).comp (χ.comp f)) x) ∈ I := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y hx hy =>
    obtain ⟨t, ht, htI⟩ := hx
    obtain ⟨u, hu, huI⟩ := hy
    refine ⟨t + u, by simp [ht, hu], ?_⟩
    convert I.add_mem htI huI using 1
    simp only [map_add]
    ring
  | single k a =>
    obtain ⟨t, ht, htI⟩ := h.exists_algebraMap_eq_trace_and_sub_mem (f k)
    refine ⟨algebraMap A R a * t, ?_, ?_⟩
    · rw [MonoidAlgebra.mapRingHom_single, asAlgebraHom_single, map_smul, smul_eq_mul, map_mul,
        ht, MonoidHom.comp_apply, RingHom.comp_apply]
    · convert I.mul_mem_left (algebraMap A R a) htI using 1
      simp only [MonoidAlgebra.lift_single, asAlgebraHom_single, MonoidHom.comp_apply,
        Units.coeHom_apply, map_smul, smul_eq_mul, map_add, map_mul]
      ring

/-- Every endomorphism of `V` commuting with `ρ` is a scalar, because the reduction of `ρ` is
absolutely irreducible. This is the hypothesis of the uniqueness and sign results for the
polarization of `ρ`, such as `Representation.IsPolarization.flip_eq_or_flip_eq_neg`. -/
theorem algebraMap_intertwiningMap_surjective (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    Function.Surjective (algebraMap A (IntertwiningMap ρ ρ)) :=
  algebraMap_intertwiningMap_surjective_of_isAbsolutelyIrreducible_baseChange
    h.isAbsolutelyIrreducible_baseChange

/-- **Transport of a lattice datum along equivalences** of the middle constituent `ρ ≃ ρ'` and of
the representation `σ ≃ σ'`: the characters `ν`, `χ` and the ideal `I` are unchanged. -/
theorem congr {V' M' : Type*} [AddCommGroup V'] [Module A V'] [Module.Free A V']
    [Module.Finite A V'] [AddCommGroup M'] [Module S M'] [Module R M'] [IsScalarTower R S M']
    {ρ' : Representation A G V'} {σ' : Representation S G M'}
    (h : IsSkinnerUrbanDatum c ν χ ρ σ I) (e : ρ.Equiv ρ') (f : σ.Equiv σ') :
    IsSkinnerUrbanDatum c ν χ ρ' σ' I where
  exists_residue_ne := h.exists_residue_ne
  algebraMap_injective := h.algebraMap_injective
  exists_isPolarization_rho :=
    let ⟨Φ, hΦ, hΦs⟩ := h.exists_isPolarization_rho
    ⟨_, hΦ.congr e, BilinForm.congr_flip_surjective e.toLinearEquiv hΦs⟩
  isAbsolutelyIrreducible_baseChange :=
    ((e.baseChange (ResidueField A)).isAbsolutelyIrreducible_iff).1
      h.isAbsolutelyIrreducible_baseChange
  isResiduallyDisjoint_ofLinearCharacter :=
    h.isResiduallyDisjoint_ofLinearCharacter.congr e (.refl _)
  isResiduallyDisjoint_companionCharacter :=
    h.isResiduallyDisjoint_companionCharacter.congr e (.refl _)
  nonempty_linearEquiv :=
    let ⟨g⟩ := h.nonempty_linearEquiv
    ⟨e.toLinearEquiv.finrank_eq ▸ f.toLinearEquiv.symm.trans g⟩
  exists_isPolarization_sigma :=
    let ⟨Φ, hΦ, hΦs⟩ := h.exists_isPolarization_sigma
    ⟨_, hΦ.congr f, BilinForm.congr_flip_surjective f.toLinearEquiv hΦs⟩
  fg_span_range v := by
    have hv : Set.range (fun g ↦ σ' g v) =
        (f.toLinearEquiv.restrictScalars R).toLinearMap '' Set.range fun g ↦ σ g (f.symm v) := by
      rw [← Set.range_comp]
      refine congrArg Set.range (funext fun g ↦ ?_)
      simpa using (IntertwiningMap.isIntertwining σ σ' f.toIntertwiningMap g (f.symm v)).symm
    rw [hv, Submodule.span_image]
    exact (h.fg_span_range _).map _
  ne_top := h.ne_top
  comap_ne_bot := h.comap_ne_bot
  quotientMk_comp_algebraMap_surjective := h.quotientMk_comp_algebraMap_surjective
  exists_algebraMap_eq_trace_and_sub_mem g := by
    rw [← f.conj_apply_self g, LinearMap.trace_conj', ← e.conj_apply_self g,
      LinearMap.trace_conj']
    exact h.exists_algebraMap_eq_trace_and_sub_mem g

end IsSkinnerUrbanDatum

variable {c : H} {ν : H →* Aˣ} {χ : G →* Aˣ} {ρ : Representation A G V}
  {σ : Representation S G M} {I : Ideal R}

/-- **Compatibility may be tested on any polarization.** For a lattice datum and any perfect
`ν`-polarization `Φ` of the middle constituent, the datum is `ν`-polarized exactly when
`Φᵗ = -ν(c) Φ` (Skinner–Urban, §4.2.2). -/
theorem isPolarizedSkinnerUrbanDatum_iff (h : IsSkinnerUrbanDatum c ν χ ρ σ I)
    {Φ : BilinForm A V} (hΦ : ρ.IsPolarization c ν Φ) (hΦs : Function.Surjective Φ.flip) :
    IsPolarizedSkinnerUrbanDatum c ν χ ρ σ I ↔ Φ.flip = -(ν c : A) • Φ := by
  refine ⟨fun hp ↦ ?_, fun hflip ↦ ⟨h, Φ, hΦ, hΦs, hflip⟩⟩
  obtain ⟨Φ', hΦ', hΦ's, hflip'⟩ := hp.exists_flip_eq_neg_smul
  exact (hΦ'.flip_eq_neg_smul_iff hΦ's hΦ hΦs h.algebraMap_intertwiningMap_surjective).1 hflip'

/-- In a `ν`-polarized lattice datum, **every** perfect `ν`-polarization `Φ` of the middle
constituent satisfies `Φᵗ = -ν(c) Φ`. -/
theorem IsPolarizedSkinnerUrbanDatum.flip_eq_neg_smul
    (h : IsPolarizedSkinnerUrbanDatum c ν χ ρ σ I) {Φ : BilinForm A V}
    (hΦ : ρ.IsPolarization c ν Φ) (hΦs : Function.Surjective Φ.flip) :
    Φ.flip = -(ν c : A) • Φ :=
  (isPolarizedSkinnerUrbanDatum_iff h.toIsSkinnerUrbanDatum hΦ hΦs).1 h

/-- **Transport of a `ν`-polarized lattice datum along equivalences** of the middle constituent
`ρ ≃ ρ'` and of the representation `σ ≃ σ'`. -/
theorem IsPolarizedSkinnerUrbanDatum.congr {V' M' : Type*} [AddCommGroup V'] [Module A V']
    [Module.Free A V'] [Module.Finite A V'] [AddCommGroup M'] [Module S M'] [Module R M']
    [IsScalarTower R S M'] {ρ' : Representation A G V'} {σ' : Representation S G M'}
    (h : IsPolarizedSkinnerUrbanDatum c ν χ ρ σ I) (e : ρ.Equiv ρ') (f : σ.Equiv σ') :
    IsPolarizedSkinnerUrbanDatum c ν χ ρ' σ' I where
  toIsSkinnerUrbanDatum := h.toIsSkinnerUrbanDatum.congr e f
  exists_flip_eq_neg_smul :=
    let ⟨Φ, hΦ, hΦs, hflip⟩ := h.exists_flip_eq_neg_smul
    ⟨_, hΦ.congr e, BilinForm.congr_flip_surjective e.toLinearEquiv hΦs, by
      rw [BilinForm.congr_flip, hflip, map_smul]⟩

end TauCeti
