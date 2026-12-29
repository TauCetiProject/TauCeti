/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.H1
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.LeftQuotient

/-!
# The relative bar complex of a subgroup and the presentation of `H₁(G, H; M)`

For a subgroup `H ≤ G` and a representation `M` of `G`, the relative left-action bar complex is
`C_*(G, H; M) = C_*(G; M) / C_*(H; M)`. It vanishes in degree zero, so its first homology is the
quotient of the `1`-chains `[g] ⊗ m` of `G` by the chains of `H` and by the boundaries
`[g] ⊗ g' • m - [g g'] ⊗ m + [g'] ⊗ m`. This is the module `TauCeti.RelativeBarH1 H M`, through
which the universal extension of `M` with trivial kernel and a section over `H` is described. This
file proves that identification, and with it that `RelativeBarH1 H M` is the relative group homology
`H₁(G, H; M)` defined from Mathlib's inhomogeneous chains.

## Main definitions

* `TauCeti.relativeBarChains H M`: the relative left-action bar complex.
* `TauCeti.relativeBarChains.homologyOneMk H M g m`: the class of `[g] ⊗ m` in its first homology.
* `TauCeti.relativeBarChains.homologyOneIso`: the isomorphism of its first homology with
  `RelativeBarH1 H M`, matching the classes `[g] ⊗ m`.
* `TauCeti.relativeBarChains.map`: the chain map induced by a map of pairs and a coefficient map.
* `TauCeti.relativeBarSequence H M`: the short exact sequence
  `C_*(H; M) ⟶ C_*(G; M) ⟶ C_*(G, H; M)`, functorial in the pair by
  `TauCeti.relativeBarSequence.map`.
* `TauCeti.relativeBarH1Iso`: the isomorphism of `RelativeBarH1 H M` with the relative group
  homology `H₁(G, H; M)`.

## Main results

* `TauCeti.relativeBarChains.isZero_X_zero`, `TauCeti.relativeBarChains.isZero_X_top`: the relative
  chains vanish in degree zero, and in every degree if `H = G`.
* `TauCeti.relativeBarChains.homologyMap_comp_homologyOneIso_hom`: `homologyOneIso` is natural; a
  map of pairs `f` and a coefficient map `u` send `[g] ⊗ m` to `[f g] ⊗ u m`.
* `TauCeti.relativeBarH1Iso_hom_mk`: the value of `relativeBarH1Iso` on `[g] ⊗ m`.
* `TauCeti.H1π_comp_ι_comp_relativeBarH1Iso_inv`: the map `H₁(G; M) ⟶ H₁(G, H; M)` sends the class
  of a cycle `∑ᵢ [gᵢ] ⊗ mᵢ` of Mathlib's chains to `∑ᵢ [gᵢ⁻¹] ⊗ mᵢ`.
* `TauCeti.relativeBarChains.leftQuotientδ_homologyOneMk`,
  `TauCeti.mk_comp_relativeBarH1Iso_hom_comp_δ`: the connecting map to `H₀(H; M)` sends `[g] ⊗ m` to
  the class of `g • m - m`, up to the sign of the mapping cone.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.1, equations (7.5)–(7.8).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Finsupp TauCeti.groupHomology

universe u

namespace TauCeti

open relativeGroupHomology

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G) (M : Rep.{u} k G)

/-- The relative left-action bar complex `C_*(G, H; M) = C_*(G; M) / C_*(H; M)` of a subgroup
`H ≤ G` and a representation `M` of `G`. -/
abbrev relativeBarChains : ChainComplex (ModuleCat k) ℕ :=
  leftQuotientChains H.subtype (𝟙 (Rep.res H.subtype M))

namespace relativeBarChains

/-- The relative chains vanish in degree zero. -/
lemma isZero_X_zero : IsZero ((relativeBarChains H M).X 0) :=
  isZero_leftQuotientChains_X_zero_of_surjective _ _ fun x ↦ ⟨x, rfl⟩

/-- For `H = G` the relative chains vanish in every degree. -/
lemma isZero_X_top (n : ℕ) : IsZero ((relativeBarChains (⊤ : Subgroup G) M).X n) :=
  isZero_leftQuotientChains_X_of_surjective _ _ (fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩)
    (fun x ↦ ⟨x, rfl⟩) n

/-- Every relative `1`-chain is a cycle. -/
lemma d_one_zero : (relativeBarChains H M).d 1 0 = 0 :=
  (isZero_X_zero H M).eq_of_tgt _ _

/-- The map from the `1`-chains of `G` to `H₁(G, H; M)`: every `1`-chain is a relative cycle, and
this is its class. -/
def classOfChain :
    (leftInhomogeneousChains M).X 1 ⟶ (relativeBarChains H M).homology 1 :=
  (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 1 ≫
    ((relativeBarChains H M).iCyclesIso 1 0 (by simp) (d_one_zero H M)).inv ≫
      (relativeBarChains H M).homologyπ 1

@[reassoc (attr := simp)]
lemma d_comp_classOfChain : (leftInhomogeneousChains M).d 2 1 ≫ classOfChain H M = 0 := by
  have h : (relativeBarChains H M).d 2 1 ≫
      ((relativeBarChains H M).iCyclesIso 1 0 (by simp) (d_one_zero H M)).inv =
        (relativeBarChains H M).toCycles 2 1 := by
    rw [Iso.comp_inv_eq]
    exact ((relativeBarChains H M).toCycles_i 2 1).symm
  rw [classOfChain, ← Hom.comm_assoc, reassoc_of% h, toCycles_comp_homologyπ, comp_zero]

@[reassoc (attr := simp)]
lemma leftChainsMap_comp_classOfChain :
    (leftChainsMap H.subtype (𝟙 (Rep.res H.subtype M))).f 1 ≫ classOfChain H M = 0 := by
  rw [classOfChain, ← comp_f_assoc, leftChainsMap_comp_leftQuotientπ, zero_f, zero_comp]

/-- `classOfChain` sends a family `x` of `1`-chains of `G` to the homology classes of the relative
cycles that they represent. -/
@[reassoc]
lemma comp_classOfChain {X : ModuleCat k} (x : X ⟶ (leftInhomogeneousChains M).X 1) :
    x ≫ classOfChain H M = (relativeBarChains H M).liftCycles
      (x ≫ (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 1) 0 (by simp)
      (by rw [d_one_zero, comp_zero]) ≫ (relativeBarChains H M).homologyπ 1 := by
  rw [classOfChain, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((relativeBarChains H M).iCycles 1)]
  simp

/-- On the `1`-cycles of `G`, `classOfChain` is the map `H₁(G; M) ⟶ H₁(G, H; M)` induced by the
projection onto the relative chains. -/
@[reassoc]
lemma iCycles_comp_classOfChain :
    (leftInhomogeneousChains M).iCycles 1 ≫ classOfChain H M =
      (leftInhomogeneousChains M).homologyπ 1 ≫
        homologyMap (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))) 1 := by
  rw [homologyπ_naturality, comp_classOfChain]
  exact congrArg (· ≫ (relativeBarChains H M).homologyπ 1)
    ((cancel_mono ((relativeBarChains H M).iCycles 1)).1 (by rw [liftCycles_i, cyclesMap_i]))

/-- The class of `[g] ⊗ m` in the first homology of the relative left-action bar complex. -/
def homologyOneMk (g : G) : M.V →ₗ[k] (relativeBarChains H M).homology 1 :=
  (classOfChain H M).hom ∘ₗ lsingle ![g]

lemma homologyOneMk_apply (g : G) (m : M.V) :
    homologyOneMk H M g m = (classOfChain H M).hom (single ![g] m) := (rfl)

/-- `homologyOneMk_apply` as an identity of morphisms. With `comp_classOfChain` it exhibits
`homologyOneMk H M g m` as the homology class of the relative cycle `[g] ⊗ m`. -/
@[reassoc (attr := simp)]
lemma lsingle_comp_classOfChain (g : G) :
    ModuleCat.ofHom (lsingle ![g]) ≫ classOfChain H M = ModuleCat.ofHom (homologyOneMk H M g) :=
  ModuleCat.hom_ext <| LinearMap.ext fun m ↦ (homologyOneMk_apply H M g m).symm

variable {H M}

/-- The **cocycle relation** `[g g'] ⊗ m = [g] ⊗ g' • m + [g'] ⊗ m` in the first homology. -/
lemma homologyOneMk_mul_apply (g g' : G) (m : M.V) :
    homologyOneMk H M (g * g') m = homologyOneMk H M g (M.ρ g' m) + homologyOneMk H M g' m := by
  have h := congr($(d_comp_classOfChain H M).hom (single ![g, g'] m))
  rw [leftInhomogeneousChains.d_def, ModuleCat.hom_comp, LinearMap.comp_apply,
    leftInhomogeneousChains.d₂₁_single, map_add, map_sub, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  simp only [homologyOneMk_apply]
  rw [eq_comm, ← sub_eq_zero, ← sub_add_eq_add_sub]
  exact h

/-- The classes `[h] ⊗ m` in the first homology vanish for `h ∈ H`. -/
lemma homologyOneMk_eq_zero_of_mem {h : G} (hh : h ∈ H) : homologyOneMk H M h = 0 := by
  ext m
  have := congr($(leftChainsMap_comp_classOfChain H M).hom (single ![(⟨h, hh⟩ : H)] m))
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, leftChainsMap_f_single, ModuleCat.hom_zero,
    LinearMap.zero_apply] at this
  rw [homologyOneMk_apply]
  convert this using 3
  · ext i
    fin_cases i
    rfl
  · simp

variable (H M)

instance : Epi (classOfChain H M) := by
  rw [classOfChain]
  infer_instance

/-- The map from the `1`-chains of `G` to the presentation `RelativeBarH1 H M`. -/
private def chainToBarH1 :
    (leftInhomogeneousChains M).X 1 ⟶ ModuleCat.of k (RelativeBarH1 H M) :=
  ModuleCat.ofHom (lsum k fun g : Fin 1 → G ↦ RelativeBarH1.mk H M (g 0))

@[reassoc]
private lemma lsingle_comp_chainToBarH1 (g : Fin 1 → G) :
    ModuleCat.ofHom (lsingle g) ≫ chainToBarH1 H M =
      ModuleCat.ofHom (RelativeBarH1.mk H M (g 0)) := by
  ext m
  simp [chainToBarH1]

private lemma leftChainsMap_comp_chainToBarH1 :
    (leftChainsMap H.subtype (𝟙 (Rep.res H.subtype M))).f 1 ≫ chainToBarH1 H M = 0 := by
  ext h : 1
  rw [lsingle_comp_leftChainsMap_f_assoc, ModuleCat.ofHom_comp, Category.assoc,
    lsingle_comp_chainToBarH1, Function.comp_apply,
    RelativeBarH1.mk_eq_zero_of_mem (H.subtype_apply (h 0) ▸ (h 0).property), ModuleCat.ofHom_zero,
    comp_zero, comp_zero]

private lemma d_comp_chainToBarH1 :
    (leftInhomogeneousChains M).d 2 1 ≫ chainToBarH1 H M = 0 := by
  rw [leftInhomogeneousChains.d_def]
  exact ModuleCat.hom_ext ((leftInhomogeneousChains.lsum_comp_d₂₁_eq_zero_iff _).2
    RelativeBarH1.mk_mul_apply)

/-- The map from the relative `1`-chains to the presentation `RelativeBarH1 H M`. -/
private def relativeChainToBarH1 :
    (relativeBarChains H M).X 1 ⟶ ModuleCat.of k (RelativeBarH1 H M) :=
  (leftQuotientπFIsCokernel _ _ 1).desc (CokernelCofork.ofπ _ (leftChainsMap_comp_chainToBarH1 H M))

private lemma leftQuotientπ_comp_relativeChainToBarH1 :
    (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 1 ≫ relativeChainToBarH1 H M =
      chainToBarH1 H M :=
  (leftQuotientπFIsCokernel _ _ 1).fac _ WalkingParallelPair.one

private lemma d_comp_relativeChainToBarH1 :
    (relativeBarChains H M).d 2 1 ≫ relativeChainToBarH1 H M = 0 := by
  rw [← cancel_epi ((leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 2), Hom.comm_assoc,
    leftQuotientπ_comp_relativeChainToBarH1, d_comp_chainToBarH1, comp_zero]

/-- The map from the homology of the relative bar complex to the presentation. -/
private def homologyToBarH1 :
    (relativeBarChains H M).homology 1 ⟶ ModuleCat.of k (RelativeBarH1 H M) :=
  (relativeBarChains H M).homologyι 1 ≫
    (relativeBarChains H M).descOpcycles (relativeChainToBarH1 H M) 2 (by simp)
      (d_comp_relativeChainToBarH1 H M)

private lemma classOfChain_comp_homologyToBarH1 :
    classOfChain H M ≫ homologyToBarH1 H M = chainToBarH1 H M := by
  simp only [classOfChain, homologyToBarH1, Category.assoc, homology_π_ι_assoc,
    iCyclesIso_inv_hom_id_assoc, p_descOpcycles]
  exact leftQuotientπ_comp_relativeChainToBarH1 H M

@[reassoc]
private lemma homologyOneMk_comp_homologyToBarH1 (g : G) :
    ModuleCat.ofHom (homologyOneMk H M g) ≫ homologyToBarH1 H M =
      ModuleCat.ofHom (RelativeBarH1.mk H M g) := by
  rw [← lsingle_comp_classOfChain_assoc, classOfChain_comp_homologyToBarH1,
    lsingle_comp_chainToBarH1, Matrix.cons_val_zero]

/-- The map `[g] ⊗ m ↦ [g] ⊗ m` from the presentation to the homology of the relative bar
complex. -/
private def barH1ToHomology :
    ModuleCat.of k (RelativeBarH1 H M) ⟶ (relativeBarChains H M).homology 1 :=
  ModuleCat.ofHom (RelativeBarH1.lift (homologyOneMk H M) homologyOneMk_mul_apply
    fun _ ↦ homologyOneMk_eq_zero_of_mem)

@[reassoc]
private lemma mk_comp_barH1ToHomology (g : G) :
    ModuleCat.ofHom (RelativeBarH1.mk H M g) ≫ barH1ToHomology H M =
      ModuleCat.ofHom (homologyOneMk H M g) :=
  ModuleCat.hom_ext <| RelativeBarH1.lift_comp_mk (homologyOneMk H M) homologyOneMk_mul_apply
    (fun _ ↦ homologyOneMk_eq_zero_of_mem) g

private lemma chainToBarH1_comp_barH1ToHomology :
    chainToBarH1 H M ≫ barH1ToHomology H M = classOfChain H M := by
  ext g : 1
  have hg : g = ![g 0] := by
    ext i
    fin_cases i
    rfl
  rw [lsingle_comp_chainToBarH1_assoc, mk_comp_barH1ToHomology, ← lsingle_comp_classOfChain, ← hg]

/-- **The first homology of the relative left-action bar complex is `RelativeBarH1`**: the relative
homology `H₁(G, H; M)` is presented by the symbols `[g] ⊗ m`, linear in `m`, with the relations
`[h] ⊗ m = 0` for `h ∈ H` and `[g g'] ⊗ m = [g] ⊗ g' • m + [g'] ⊗ m`. -/
def homologyOneIso :
    (relativeBarChains H M).homology 1 ≅ ModuleCat.of k (RelativeBarH1 H M) where
  hom := homologyToBarH1 H M
  inv := barH1ToHomology H M
  hom_inv_id := by
    rw [← cancel_epi (classOfChain H M), reassoc_of% (classOfChain_comp_homologyToBarH1 H M),
      chainToBarH1_comp_barH1ToHomology, Category.comp_id]
  inv_hom_id := by
    have h (g : G) : ModuleCat.ofHom (RelativeBarH1.mk H M g) ≫ barH1ToHomology H M ≫
        homologyToBarH1 H M = ModuleCat.ofHom (RelativeBarH1.mk H M g) ≫ 𝟙 _ := by
      rw [mk_comp_barH1ToHomology_assoc, homologyOneMk_comp_homologyToBarH1, Category.comp_id]
    exact ModuleCat.hom_ext <| RelativeBarH1.hom_ext fun g ↦ ModuleCat.hom_ext_iff.1 (h g)

/-- The isomorphism `homologyOneIso` on the class of a `1`-chain: `∑ᵢ [gᵢ] ⊗ mᵢ` is sent to the
same sum of symbols in `RelativeBarH1 H M`. -/
@[reassoc (attr := simp)]
lemma classOfChain_comp_homologyOneIso_hom :
    classOfChain H M ≫ (homologyOneIso H M).hom =
      ModuleCat.ofHom (lsum k fun g : Fin 1 → G ↦ RelativeBarH1.mk H M (g 0)) := by
  rw [homologyOneIso, classOfChain_comp_homologyToBarH1, chainToBarH1]

/-- The isomorphism `homologyOneIso` sends the class of `[g] ⊗ m` to the symbol `[g] ⊗ m`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma homologyOneMk_comp_homologyOneIso_hom (g : G) :
    ModuleCat.ofHom (homologyOneMk H M g) ≫ (homologyOneIso H M).hom =
      ModuleCat.ofHom (RelativeBarH1.mk H M g) := by
  rw [homologyOneIso, homologyOneMk_comp_homologyToBarH1]

/-- The inverse of `homologyOneIso` sends the symbol `[g] ⊗ m` to the class of `[g] ⊗ m`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma mk_comp_homologyOneIso_inv (g : G) :
    ModuleCat.ofHom (RelativeBarH1.mk H M g) ≫ (homologyOneIso H M).inv =
      ModuleCat.ofHom (homologyOneMk H M g) := by
  rw [homologyOneIso, mk_comp_barH1ToHomology]

/-! ### The connecting map -/

/-- The map `H₁(G, H; M) ⟶ H₀(H; M)` of the long exact sequence of left-action chains sends
`[g] ⊗ m` to the class of `g • m - m`. -/
lemma leftQuotientδ_homologyOneMk (g : G) (m : M.V) :
    (leftQuotientδ (𝟙 (Rep.res H.subtype M)) H.subtype_injective 0 ≫
        (homologyLeftInhomogeneousChainsIso (Rep.res H.subtype M) 0).hom).hom
          (homologyOneMk H M g m) =
      (_root_.groupHomology.H0π (Rep.res H.subtype M)).hom (M.ρ g m - m) := by
  -- Lift `[g] ⊗ m` to a `1`-chain of `G`, whose boundary is `[] ⊗ (g • m - m)`.
  let x₀ : ModuleCat.of k M.V ⟶ ModuleCat.of k (Rep.res H.subtype M).V :=
    ModuleCat.ofHom (M.ρ g - LinearMap.id)
  have hd : ModuleCat.ofHom (lsingle ![g]) ≫ (leftInhomogeneousChains M).d 1 0 =
      ModuleCat.ofHom (lsingle ![] ∘ₗ (M.ρ g - LinearMap.id)) := by
    rw [leftInhomogeneousChains.d_def]
    refine ModuleCat.hom_ext <| LinearMap.ext fun (m : M.V) ↦ ?_
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, lsingle_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    exact leftInhomogeneousChains.d₁₀_single g m
  have hx : (x₀ ≫ ModuleCat.ofHom (lsingle ![])) ≫
      (leftChainsMap H.subtype (𝟙 (Rep.res H.subtype M))).f 0 =
        ModuleCat.ofHom (lsingle ![g]) ≫ (leftInhomogeneousChains M).d 1 0 := by
    rw [hd, Category.assoc, lsingle_comp_leftChainsMap_f,
      Subsingleton.elim (H.subtype ∘ ![]) ![]]
    ext m : 2
    simp [x₀]
  have hx₁ : (x₀ ≫ ModuleCat.ofHom (lsingle ![])) ≫
      (leftInhomogeneousChains (Rep.res H.subtype M)).d 0 ((ComplexShape.down ℕ).next 0) = 0 := by
    rw [HomologicalComplex.shape _ _ _ (by simp), comp_zero]
  have key : ModuleCat.ofHom (homologyOneMk H M g) ≫ leftQuotientδ (𝟙 (Rep.res H.subtype M))
      H.subtype_injective 0 ≫ (homologyLeftInhomogeneousChainsIso (Rep.res H.subtype M) 0).hom =
        x₀ ≫ _root_.groupHomology.H0π (Rep.res H.subtype M) := by
    rw [← lsingle_comp_classOfChain, comp_classOfChain, Category.assoc,
      liftCycles_homologyπ_leftQuotientδ_assoc H.subtype_injective _ _ hx _ hx₁]
    exact liftCycles_lsingle_homologyπ_comp_homologyLeftInhomogeneousChainsIso_hom x₀ hx₁
  simpa [x₀] using congr(($key).hom m)

/-! ### Functoriality -/

section Functoriality

variable {G' : Type u} [Group G'] {H' : Subgroup G'} {M' : Rep.{u} k G'} {H M}

/-- The chain map `C_*(G, H; M) ⟶ C_*(G', H'; M')`, `[g₁|…|gₙ] ⊗ m ↦ [f g₁|…|f gₙ] ⊗ u m`, induced
by a group homomorphism `f : G →* G'` with `f(H) ≤ H'` and a coefficient map `u : M ⟶ Res_f M'`. -/
def map (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    relativeBarChains H M ⟶ relativeBarChains H' M' :=
  leftQuotientMap (a := (f.comp H.subtype).codRestrict H' fun h ↦ hf h.property)
    (α := (Rep.resFunctor H.subtype).map u) (b := f) (β := u) rfl fun _ ↦ rfl

@[reassoc (attr := simp)]
lemma leftQuotientπ_comp_map (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M)) ≫ map f hf u =
      leftChainsMap f u ≫ leftQuotientπ H'.subtype (𝟙 (Rep.res H'.subtype M')) :=
  leftQuotientπ_comp_leftQuotientMap ..

@[simp]
lemma map_id : map (.id G) H.comap_id.ge (𝟙 M) = 𝟙 (relativeBarChains H M) :=
  leftQuotientMap_id

/-- The chain maps induced by maps of pairs compose. -/
@[reassoc]
lemma map_comp_map {G'' : Type u} [Group G''] {H'' : Subgroup G''} {M'' : Rep.{u} k G''}
    (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (f' : G' →* G'') (hf' : H' ≤ H''.comap f') (u' : M' ⟶ Rep.res f' M'') :
    map f hf u ≫ map f' hf' u' =
      map (H' := H'') (f'.comp f)
        (by rw [← Subgroup.comap_comap]; exact hf.trans (Subgroup.comap_mono hf'))
        (u ≫ (Rep.resFunctor f).map u') :=
  leftQuotientMap_comp_leftQuotientMap ..

/-- `classOfChain` is natural in the pair. -/
@[reassoc]
lemma classOfChain_comp_homologyMap (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    classOfChain H M ≫ homologyMap (map f hf u) 1 =
      (leftChainsMap f u).f 1 ≫ classOfChain H' M' := by
  have h : ((relativeBarChains H M).iCyclesIso 1 0 (by simp) (d_one_zero H M)).inv ≫
      cyclesMap (map f hf u) 1 = (map f hf u).f 1 ≫
        ((relativeBarChains H' M').iCyclesIso 1 0 (by simp) (d_one_zero H' M')).inv := by
    rw [← cancel_mono ((relativeBarChains H' M').iCycles 1)]
    simp
  rw [classOfChain, classOfChain, Category.assoc, Category.assoc, homologyπ_naturality,
    reassoc_of% h, ← comp_f_assoc, leftQuotientπ_comp_map, comp_f_assoc]

@[simp]
lemma homologyMap_homologyOneMk (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') (g : G)
    (m : M.V) :
    (homologyMap (map f hf u) 1).hom (homologyOneMk H M g m) =
      homologyOneMk H' M' (f g) (u.hom m) := by
  have h := congr($(classOfChain_comp_homologyMap f hf u).hom (single ![g] m))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    leftChainsMap_f_single] at h
  rw [homologyOneMk_apply, homologyOneMk_apply, h]
  congr 2
  ext i
  fin_cases i
  rfl

/-- The presentation `homologyOneIso` is natural in the pair. -/
@[reassoc]
theorem homologyMap_comp_homologyOneIso_hom (f : G →* G') (hf : H ≤ H'.comap f)
    (u : M ⟶ Rep.res f M') :
    homologyMap (map f hf u) 1 ≫ (homologyOneIso H' M').hom =
      (homologyOneIso H M).hom ≫ ModuleCat.ofHom (RelativeBarH1.map f hf u) := by
  rw [← Iso.inv_comp_eq]
  refine ModuleCat.hom_ext (RelativeBarH1.hom_ext fun g ↦ LinearMap.ext fun m ↦ ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  rw [mk_comp_homologyOneIso_inv_apply, homologyMap_homologyOneMk,
    homologyOneMk_comp_homologyOneIso_hom_apply, RelativeBarH1.map_mk]

end Functoriality

end relativeBarChains

/-! ### The short exact sequence of a pair -/

/-- The short complex `C_*(H; M) ⟶ C_*(G; M) ⟶ C_*(G, H; M)` of left-action bar complexes of a
subgroup `H ≤ G` and a representation `M` of `G`. Its third term is `TauCeti.relativeBarChains`. -/
abbrev relativeBarSequence : ShortComplex (ChainComplex (ModuleCat k) ℕ) :=
  leftQuotientShortComplex H.subtype (𝟙 (Rep.res H.subtype M))

namespace relativeBarSequence

/-- The relative chains are the quotient of the chains of `G` by those of `H`. -/
lemma shortExact : (relativeBarSequence H M).ShortExact :=
  leftQuotientShortComplex_shortExact _ H.subtype_injective

variable {H M} {G' : Type u} [Group G'] {H' : Subgroup G'} {M' : Rep.{u} k G'}

/-- Morphisms between the sequences of two pairs are determined by the maps on the chains of the
groups. -/
lemma hom_ext {φ ψ : relativeBarSequence H M ⟶ relativeBarSequence H' M'} (h : φ.τ₂ = ψ.τ₂) :
    φ = ψ := by
  have := (shortExact H M).epi_g
  have := (shortExact H' M').mono_f
  refine ShortComplex.hom_ext _ _ ?_ h ?_
  · rw [← cancel_mono (relativeBarSequence H' M').f, φ.comm₁₂, ψ.comm₁₂, h]
  · rw [← cancel_epi (relativeBarSequence H M).g, ← φ.comm₂₃, ← ψ.comm₂₃, h]

/-- The morphism of sequences induced by a group homomorphism `f : G →* G'` with `f(H) ≤ H'` and a
coefficient map `u : M ⟶ Res_f M'`. -/
def map (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    relativeBarSequence H M ⟶ relativeBarSequence H' M' :=
  leftQuotientShortComplexMap (a := (f.comp H.subtype).codRestrict H' fun h ↦ hf h.property)
    (α := (Rep.resFunctor H.subtype).map u) (b := f) (β := u) rfl fun _ ↦ rfl

@[simp]
lemma map_τ₁ (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    (map f hf u).τ₁ = leftChainsMap ((f.comp H.subtype).codRestrict H' fun h ↦ hf h.property)
      ((Rep.resFunctor H.subtype).map u) :=
  leftQuotientShortComplexMap_τ₁ ..

@[simp]
lemma map_τ₂ (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    (map f hf u).τ₂ = leftChainsMap f u :=
  leftQuotientShortComplexMap_τ₂ ..

@[simp]
lemma map_τ₃ (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    (map f hf u).τ₃ = relativeBarChains.map f hf u :=
  -- `relativeBarChains.map` is by definition the map of quotient complexes of this square.
  leftQuotientShortComplexMap_τ₃ ..

@[simp]
lemma map_id : map (.id G) H.comap_id.ge (𝟙 M) = 𝟙 (relativeBarSequence H M) :=
  hom_ext <| by rw [map_τ₂, leftChainsMap_id, ShortComplex.id_τ₂]

@[reassoc]
lemma map_comp_map {G'' : Type u} [Group G''] {H'' : Subgroup G''} {M'' : Rep.{u} k G''}
    (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (f' : G' →* G'') (hf' : H' ≤ H''.comap f') (u' : M' ⟶ Rep.res f' M'') :
    map f hf u ≫ map f' hf' u' =
      map (H' := H'') (f'.comp f)
        (by rw [← Subgroup.comap_comap]; exact hf.trans (Subgroup.comap_mono hf'))
        (u ≫ (Rep.resFunctor f).map u') :=
  hom_ext <| by rw [ShortComplex.comp_τ₂, map_τ₂, map_τ₂, map_τ₂, leftChainsMap_comp]

end relativeBarSequence

/-! ### Comparison with relative group homology -/

/-- **`RelativeBarH1` is the first relative group homology**: the module presented by the symbols
`[g] ⊗ m` is isomorphic to `H₁(G, H; M)`, defined by the mapping cone of Mathlib's inhomogeneous
chains. -/
def relativeBarH1Iso : ModuleCat.of k (RelativeBarH1 H M) ≅
    relativeGroupHomology H.subtype (𝟙 (Rep.res H.subtype M)) 1 :=
  (relativeBarChains.homologyOneIso H M).symm ≪≫
    leftQuotientHomologyIso (𝟙 (Rep.res H.subtype M)) H.subtype_injective 1

/-- The comparison `relativeBarH1Iso` sends the symbol `[g] ⊗ m` to the image of its class in the
homology of the relative bar complex. -/
lemma relativeBarH1Iso_hom_mk (g : G) (m : M.V) :
    (relativeBarH1Iso H M).hom.hom (RelativeBarH1.mk H M g m) =
      (leftQuotientHomologyIso (𝟙 (Rep.res H.subtype M)) H.subtype_injective 1).hom.hom
        (relativeBarChains.homologyOneMk H M g m) := by
  rw [relativeBarH1Iso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply, Iso.symm_hom,
    relativeBarChains.mk_comp_homologyOneIso_inv_apply]

/-- Under `relativeBarH1Iso`, the connecting map `TauCeti.relativeGroupHomology.δ` of the mapping
cone sends `[g] ⊗ m` to the class of `m - g • m` in `H₀(H; M)`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem mk_comp_relativeBarH1Iso_hom_comp_δ (g : G) :
    ModuleCat.ofHom (RelativeBarH1.mk H M g) ≫ (relativeBarH1Iso H M).hom ≫
        δ H.subtype (𝟙 (Rep.res H.subtype M)) 0 =
      ModuleCat.ofHom (LinearMap.id - M.ρ g) ≫
        _root_.groupHomology.H0π (Rep.res H.subtype M) := by
  ext m : 2
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  rw [relativeBarH1Iso_hom_mk, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    leftQuotientHomologyIso_hom_comp_δ, ModuleCat.hom_neg, LinearMap.neg_apply,
    relativeBarChains.leftQuotientδ_homologyOneMk, ← map_neg, neg_sub]

open _root_.groupHomology in
/-- Under `relativeBarH1Iso`, the map `TauCeti.relativeGroupHomology.ι` from `H₁(G; M)` sends the
class of a `1`-cycle `∑ᵢ [gᵢ] ⊗ mᵢ` of Mathlib's inhomogeneous chains to `∑ᵢ [gᵢ⁻¹] ⊗ mᵢ`. The
inverses compare Mathlib's convention with the left-action one. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem H1π_comp_ι_comp_relativeBarH1Iso_inv :
    H1π M ≫ ι H.subtype (𝟙 (Rep.res H.subtype M)) 1 ≫ (relativeBarH1Iso H M).inv =
      ModuleCat.ofHom ((lsum k fun g ↦ RelativeBarH1.mk H M g⁻¹) ∘ₗ (cycles₁ M).subtype) := by
  have hι : ι H.subtype (𝟙 (Rep.res H.subtype M)) 1 ≫
      (leftQuotientHomologyIso (𝟙 (Rep.res H.subtype M)) H.subtype_injective 1).inv =
        (homologyLeftInhomogeneousChainsIso M 1).inv ≫
          homologyMap (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))) 1 := by
    rw [Iso.comp_inv_eq, Category.assoc, homologyMap_leftQuotientπ_comp_leftQuotientHomologyIso_hom,
      Iso.inv_hom_id_assoc]
  have hchain : (chainsIso₁ M).inv ≫ (leftInhomogeneousChainsIso M).inv.f 1 ≫
      ModuleCat.ofHom (lsum k fun g : Fin 1 → G ↦ RelativeBarH1.mk H M (g 0)) =
        ModuleCat.ofHom (lsum k fun g ↦ RelativeBarH1.mk H M g⁻¹) := by
    refine ModuleCat.hom_ext <| lhom_ext fun g m ↦ ?_
    have h : (chainsIso₁ M).inv.hom (single g m) = single ![g] m := by
      have hg : (uniqueElim g : Fin 1 → G) = ![g] := by
        ext i
        fin_cases i
        rfl
      simp [chainsIso₁, hg]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, lsum_single]
    rw [h, leftInhomogeneousChainsIso_inv_f_single, lsum_single]
    simp
  rw [relativeBarH1Iso, Iso.trans_inv, Iso.symm_inv, reassoc_of% hι, H1π,
    homologyLeftInhomogeneousChainsIso_inv, Category.assoc, homologyπ_naturality_assoc,
    ← relativeBarChains.iCycles_comp_classOfChain_assoc,
    relativeBarChains.classOfChain_comp_homologyOneIso_hom, cyclesMap_i_assoc,
    isoCycles₁_inv_comp_iCycles_assoc, hchain]
  -- `cycles₁ M` is by definition the kernel on which Mathlib's `moduleCatLeftHomologyData.i` is the
  -- inclusion, and `ModuleCat.ofHom` commutes with composition by definition.
  rfl

end TauCeti
