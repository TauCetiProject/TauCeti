/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic
import TauCeti.RepresentationTheory.Rep.Flat
import TauCeti.RepresentationTheory.Rep.Projective

/-!
# Group homology with projective and flat coefficients

Let `k` be a commutative ring and `G` a group. If a representation `A` of `G` over `k` is
projective as a `k[G]`-module, then `Hₙ(G, A) = 0` for every `n > 0`: `A` is a retract of the
module `Ind_⊥^G A` induced from the trivial subgroup, whose positive-degree homology vanishes by
Shapiro's lemma. When `G` is commutative, so that `k[G]` is a commutative ring, the same vanishing
holds for every `A` that is flat as a `k[G]`-module. Group homology is `Tor^{k[G]}_•(k, A)`, and
`Tor` vanishes in positive degrees on a flat argument (Brown, *Cohomology of Groups*, III §6).

The flat case is proved by dimension shifting along a projective presentation
`0 ⟶ K ⟶ P ⟶ A ⟶ 0` in `Rep k G`. The kernel `K` is again flat, and the projective `P` has no
positive-degree homology, so `Hₙ₊₂(G, A) ≅ Hₙ₊₁(G, K)` and induction reduces everything to degree
one. There the long exact sequence identifies `H₁(G, A)` with the kernel of `K_G ⟶ P_G`, and this
map of coinvariants is injective because `K ∩ I P = I K` for the augmentation ideal `I` of `k[G]`
when `P ⧸ K ≅ A` is flat. These two facts about flat representations,
`TauCeti.Rep.flat_X₁_of_shortExact` and `TauCeti.Rep.coinvariantsFunctor_map_f_injective_of_flat`,
are proved in `TauCeti.RepresentationTheory.Rep.Flat`.

Mathlib's flatness `Module.Flat` is only defined over commutative rings, which is why the flat case
assumes `G` commutative; the projective case holds for every group. Together with
`TauCeti.groupHomology.isIso_coinfNatTrans_app_of_isZero_groupHomology_res`, the flat case shows
that coinflation `Hₙ(G, A) ⟶ Hₙ(G ⧸ S, A_S)` is an isomorphism whenever the restriction of `A` to
a commutative normal subgroup `S` is flat over `k[S]`. This is how a free `ℂ_p[T]`-module of
compactly supported functions is used in Spiess's vanishing theorem (Charollois–Dasgupta,
Theorem 5.1).

## Main statements

* `TauCeti.groupHomology.isZero_groupHomology_succ_of_projective`: `Hₙ₊₁(G, A) = 0` when `A` is a
  projective `k[G]`-module.
* `TauCeti.groupHomology.isZero_groupHomology_succ_of_flat`: `Hₙ₊₁(G, A) = 0` when `G` is
  commutative and `A` is a flat `k[G]`-module.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §§2 and 6.
* P. Charollois and S. Dasgupta, *Integral Eisenstein cocycles on GLₙ, I: Sczech's cocycle and
  p-adic L-functions of totally real fields*, Cambridge J. Math. 2 (2014), proof of Theorem 5.1.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.groupHomology

open _root_.groupHomology _root_.Rep

variable {k G : Type u} [CommRing k]

/-- **Projective coefficients have no higher homology.** If a representation `A` of a group `G`
is a projective `k[G]`-module, then `Hₙ₊₁(G, A) = 0`. -/
theorem isZero_groupHomology_succ_of_projective [Group G] (A : Rep.{u} k G)
    [Module.Projective (MonoidAlgebra k G) A.ρ.asModule] (n : ℕ) :
    IsZero (groupHomology A (n + 1)) := by
  have : Projective A := (projective_iff_moduleProjective A).2 ‹_›
  -- `A` is a retract of `Ind_⊥^G A`, whose positive-degree homology vanishes.
  have h := (Retract.mk _ _ (Projective.factorThru_comp (𝟙 A) (indBotCounit A))).map
    (functor k G (n + 1))
  exact (IsZero.iff_id_eq_zero _).2
    (h.retract.symm.trans (by rw [(isZero_indBot_succ A.V n).eq_zero_of_tgt h.i, zero_comp]))

variable [CommGroup G]

/-- **Flat coefficients have no higher homology.** If a representation `A` of a commutative group
`G` is a flat `k[G]`-module, then `Hₙ₊₁(G, A) = 0`. -/
theorem isZero_groupHomology_succ_of_flat (A : Rep.{u} k G)
    [Module.Flat (MonoidAlgebra k G) A.ρ.asModule] (n : ℕ) :
    IsZero (groupHomology A (n + 1)) := by
  induction n generalizing A with
  | zero => ?_
  | succ n ih => ?_
  -- Present `A` as the quotient of a projective `P` by a kernel `K`.
  all_goals
    obtain ⟨T, hT, hP, rfl⟩ : ∃ T : ShortComplex (Rep.{u} k G), T.ShortExact ∧
        Projective T.X₂ ∧ T.X₃ = A :=
      ⟨_, TauCeti.kernelSequence_shortExact (Projective.π A),
        inferInstanceAs (Projective (Projective.over A)), rfl⟩
    have : Module.Projective (MonoidAlgebra k G) T.X₂.ρ.asModule :=
      (projective_iff_moduleProjective.{u} T.X₂).1 inferInstance
  case zero =>
    -- `H₀(G, K) ⟶ H₀(G, P)` is the map of coinvariants, which is injective.
    have : Mono ((coinvariantsFunctor k G).map T.f) :=
      (ModuleCat.mono_iff_injective _).2 (Rep.coinvariantsFunctor_map_f_injective_of_flat hT)
    have : Mono (map (MonoidHom.id G) T.f 0 ≫ (H0Iso T.X₂).hom) := by
      rw [map_id_comp_H0Iso_hom]
      infer_instance
    have hmono : Mono (map (MonoidHom.id G) T.f 0) := mono_of_mono _ (H0Iso T.X₂).hom
    -- Hence the connecting map `H₁(G, A) ⟶ H₀(G, K)` is zero, and so is `H₁(G, P) ⟶ H₁(G, A)`.
    exact (mapShortComplex₃_exact hT rfl).isZero_X₂_iff.2
      ⟨(isZero_groupHomology_succ_of_projective _ 0).eq_of_src _ _,
        (mapShortComplex₁_exact hT rfl).mono_g_iff.1 hmono⟩
  case succ =>
    -- `K` is flat, and the connecting map `Hₙ₊₂(G, A) ⟶ Hₙ₊₁(G, K)` is an isomorphism.
    have : Module.Flat (MonoidAlgebra k G) T.X₁.ρ.asModule := Rep.flat_X₁_of_shortExact hT
    have := isIso_δ_of_isZero hT (n + 1) (isZero_groupHomology_succ_of_projective _ (n + 1))
      (isZero_groupHomology_succ_of_projective _ n)
    exact (ih _).of_iso (asIso (δ hT (n + 2) (n + 1) rfl))

end TauCeti.groupHomology
