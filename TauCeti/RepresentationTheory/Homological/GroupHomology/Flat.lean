/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RingTheory.Smooth.Quotient
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
import TauCeti.RepresentationTheory.Rep.Projective
import TauCeti.RingTheory.Flat.Extensions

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
when `P ⧸ K ≅ A` is flat (`LinearMap.ker_inf_smul_top_eq_smul_of_flat`).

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
* `Rep.flat_X₁_of_shortExact`: in a short exact sequence of representations of a commutative monoid
  whose last two terms are flat over `k[G]`, so is the first.
* `TauCeti.groupHomology.coinvariantsFunctor_map_f_injective_of_flat`: in a short exact sequence
  of representations of a commutative monoid whose last term is flat over `k[G]`, the first map
  stays injective on coinvariants.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §§2 and 6.
* P. Charollois and S. Dasgupta, *Integral Eisenstein cocycles on GLₙ, I: Sczech's cocycle and
  p-adic L-functions of totally real fields*, Cambridge J. Math. 2 (2014), proof of Theorem 5.1.
-/

public section

universe u

open CategoryTheory Limits

namespace Rep

variable {k G : Type u} [CommRing k] [CommMonoid G]

/-- In a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations of a commutative monoid
`G`, if `X₂` and `X₃` are flat `k[G]`-modules, then so is `X₁`. -/
theorem flat_X₁_of_shortExact {T : ShortComplex (Rep.{u} k G)} (hT : T.ShortExact)
    [Module.Flat (MonoidAlgebra k G) T.X₂.ρ.asModule]
    [Module.Flat (MonoidAlgebra k G) T.X₃.ρ.asModule] :
    Module.Flat (MonoidAlgebra k G) T.X₁.ρ.asModule :=
  -- The equivalence with `k[G]`-modules carries `T` to a short exact sequence of modules.
  have hT' := hT.map_of_exact (toModuleMonoidAlgebra (k := k) (G := G))
  have : Module.Flat (MonoidAlgebra k G) (T.map toModuleMonoidAlgebra).X₂ :=
    ‹Module.Flat _ T.X₂.ρ.asModule›
  have : Module.Flat (MonoidAlgebra k G) (T.map toModuleMonoidAlgebra).X₃ :=
    ‹Module.Flat _ T.X₃.ρ.asModule›
  ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT'.exact)
    |>.flat_left_of_injective_of_surjective hT'.moduleCat_injective_f hT'.moduleCat_surjective_g

end Rep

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

/-- In a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations of a commutative monoid
`G` whose last term is a flat `k[G]`-module, the induced map of coinvariants `(X₁)_G ⟶ (X₂)_G` is
injective. Equivalently, `X₁ ∩ I X₂ = I X₁` for the augmentation ideal `I` of `k[G]`. -/
theorem coinvariantsFunctor_map_f_injective_of_flat [CommMonoid G] {T : ShortComplex (Rep.{u} k G)}
    (hT : T.ShortExact) [Module.Flat (MonoidAlgebra k G) T.X₃.ρ.asModule] :
    Function.Injective ((coinvariantsFunctor k G).map T.f) := by
  -- The equivalence with `k[G]`-modules carries `T` to a short exact sequence of modules.
  have hT' := hT.map_of_exact (toModuleMonoidAlgebra (k := k) (G := G))
  let f : T.X₁.ρ.asModule →ₗ[MonoidAlgebra k G] T.X₂.ρ.asModule :=
    (toModuleMonoidAlgebra.map T.f).hom
  let g : T.X₂.ρ.asModule →ₗ[MonoidAlgebra k G] T.X₃.ρ.asModule :=
    (toModuleMonoidAlgebra.map T.g).hom
  have hf : Function.Injective f := hT'.moduleCat_injective_f
  have hfg : Function.Exact f g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT'.exact
  set I := RingHom.ker (MonoidAlgebra.augmentation k G)
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ c
  simp only [coinvariantsFunctor_map_hom] at hc
  rw [Representation.Coinvariants.map_mk, Representation.Coinvariants.mk_eq_zero,
    Representation.mem_coinvariantsKer_iff_mem_ker_augmentation_smul_top] at hc
  rw [Representation.Coinvariants.mk_eq_zero,
    Representation.mem_coinvariantsKer_iff_mem_ker_augmentation_smul_top]
  -- On `asModule`, the map `T.f` is `f`, so `hc` says `f x ∈ I • ⊤`. Then `f x` lies in
  -- `ker g ⊓ I • ⊤ = I • ker g = I • range f`, and injectivity of `f` puts `x` in `I • ⊤`.
  have hmem : f (T.X₁.ρ.asModuleEquiv.symm x) ∈ I • LinearMap.ker g := by
    rw [← LinearMap.ker_inf_smul_top_eq_smul_of_flat I g hT'.moduleCat_surjective_g]
    exact ⟨hfg.apply_apply_eq_zero _, hc⟩
  rw [hfg.linearMap_ker_eq, LinearMap.range_eq_map, ← Submodule.map_smul''] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  exact hf hyx ▸ hy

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
      (ModuleCat.mono_iff_injective _).2 (coinvariantsFunctor_map_f_injective_of_flat hT)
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
