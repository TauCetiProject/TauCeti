/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Height
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.FirstMain.Lift
public import TauCeti.RepresentationTheory.Modular.Splitting.ResidueField
public import TauCeti.RingTheory.Cyclotomic.ComplexField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.NormalPSubgroup

/-!
# The height zero property and the Alperin-McKay property

Let `p` be a prime, `G` a finite group, `(K, O, k)` a `p`-modular system and `B` a block of `O[G]`
with defect group `D`. Two properties of `B` compare its characters of height zero with its defect
group.

* The **height zero property** of `B`: every ordinary character of `B` has height zero exactly when
  `D` is abelian.
* The **Alperin-McKay property** of `B`: `|Irr₀(B)| = |Irr₀(b')|`, where `b'` is the Brauer
  correspondent of `B`, the block of `O[N_G(D)]` that reduces to `Br_D(e_B)`.

Brauer's height zero property at `p` (`TauCeti.HeightZeroProperty`) and the Alperin-McKay property
at `p` (`TauCeti.AlperinMcKayProperty`) say that these hold for every block of every finite group
`G`, over the completion of `ℚ(ζ_e)`, `e` the exponent of `G`, at every place over `p`. This is a
splitting `p`-modular system for `G` and all its subgroups. Both properties are predicates: this
file proves neither for all groups, only for some classes of blocks.

The defect groups of `B` are those of its reduction `e_B ∈ k[G]`, and a block has several, conjugate
in `G`. The predicates quantify over all of them.

The Brauer correspondent is defined here by its reduction, so that the Alperin-McKay property of a
block needs no hypothesis on `k`. When `k` splits `N_G(D)` it is the block
`TauCeti.brauerCorrespondenceLift` of Brauer's first main theorem
(`TauCeti.IsBlockIdempotent.blockAlperinMcKayProperty_iff_brauerCorrespondenceLift`). The residue
fields of the completions of `ℚ(ζ_e)` do split `N_G(D)`
(`TauCeti.alperinMcKayProperty_iff_brauerCorrespondenceLift`).

## Main definitions

* `TauCeti.BlockHeightZeroProperty K p b`, `TauCeti.BlockAlperinMcKayProperty K p b`: the two
  properties of the block with idempotent `b`.
* `TauCeti.HeightZeroProperty p`, `TauCeti.AlperinMcKayProperty p`: the two properties at the
  prime `p`.

## Main results

* `TauCeti.IsBlockIdempotent.blockHeightZeroProperty_iff`,
  `TauCeti.IsBlockIdempotent.blockAlperinMcKayProperty_iff`: each property may be checked on one
  defect group.
* `TauCeti.IsBlockIdempotent.blockHeightZeroProperty_of_blockDefect_eq_zero`,
  `TauCeti.blockHeightZeroProperty_of_isMulCommutative`: the height zero property for blocks of
  defect zero and for commutative groups.
* `TauCeti.IsBlockIdempotent.blockAlperinMcKayProperty_of_normal`: the Alperin-McKay property for
  blocks with a normal defect group, where `N_G(D) = G` and `b' = B`; hence
  `TauCeti.IsBlockIdempotent.blockAlperinMcKayProperty_of_blockDefect_eq_zero` for blocks of defect
  zero and `TauCeti.IsBlockIdempotent.blockAlperinMcKayProperty_of_isPGroup` for `p`-groups.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  <https://www.uv.es/jomimar8/pdfs/course%20notes.pdf>, Conjecture 9.7, p. 60, and Conjecture 9.9,
  p. 61.
* G. Malle, G. Navarro, A. A. Schaeffer Fry, P. H. Tiep, *Brauer's height zero conjecture*, Ann. of
  Math. 200 (2024), arXiv:2209.04736 (numbering of v2), §1, p. 2.
* L. Ruhstorfer, *The Alperin–McKay and Brauer's height zero conjecture for the prime 2*, Ann. of
  Math. 201 (2025), 379–457, arXiv:2204.06373, Introduction.
-/

public section

open CategoryTheory IsDedekindDomain IsLocalRing MonoidAlgebra NumberField TauCeti.Cyclotomic

namespace TauCeti

/-! ### The two properties of a block -/

section Defs

variable {O G : Type*} [CommRing O] [IsLocalRing O] [Group G] (K : Type*) [Field K] [Algebra O K]

/-- **Brauer's height zero property** of the block of `O[G]` with idempotent `b`: for every defect
group `D` of the block, all its ordinary characters over `K` have height zero exactly when `D` is
abelian (Martínez, Conjecture 9.7, p. 60). -/
def BlockHeightZeroProperty (p : ℕ) (b : Subalgebra.center O (MonoidAlgebra O G)) : Prop :=
  ∀ D : Subgroup G,
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D →
    (heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G) =
        blockCharacters K (b : MonoidAlgebra O G) ↔ IsMulCommutative D)

/-- The **Alperin-McKay property** of the block of `O[G]` with idempotent `b`: for every defect
group `D` of the block, it has as many ordinary characters of height zero over `K` as its Brauer
correspondent, the block of `O[N_G(D)]` whose reduction is the Brauer correspondent `Br_D(e_B)` of
the reduction of `b` (Martínez, Conjecture 9.9, p. 61). -/
def BlockAlperinMcKayProperty (p : ℕ) (b : Subalgebra.center O (MonoidAlgebra O G)) : Prop :=
  ∀ D : Subgroup G,
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D →
    ∀ b' : Subalgebra.center O (MonoidAlgebra O (Subgroup.normalizer (D : Set G))),
      IsBlockIdempotent b' →
      (centerMapRingHom _ (residue O) b' :
          MonoidAlgebra (ResidueField O) (Subgroup.normalizer (D : Set G))) =
        brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G))
          (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) →
      (heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G)).ncard =
        (heightZeroCharacters K p (residue O)
          (b' : MonoidAlgebra O (Subgroup.normalizer (D : Set G)))).ncard

variable {K} {p : ℕ} {b : Subalgebra.center O (MonoidAlgebra O G)}

/-- The defining formula of `TauCeti.BlockHeightZeroProperty`. -/
theorem blockHeightZeroProperty_def : BlockHeightZeroProperty K p b ↔
    ∀ D : Subgroup G,
      IsDefectGroup (ResidueField O) p
        (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D →
      (heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G) =
          blockCharacters K (b : MonoidAlgebra O G) ↔ IsMulCommutative D) :=
  Iff.rfl

/-- The defining formula of `TauCeti.BlockAlperinMcKayProperty`. -/
theorem blockAlperinMcKayProperty_def : BlockAlperinMcKayProperty K p b ↔
    ∀ D : Subgroup G,
      IsDefectGroup (ResidueField O) p
        (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D →
      ∀ b' : Subalgebra.center O (MonoidAlgebra O (Subgroup.normalizer (D : Set G))),
        IsBlockIdempotent b' →
        (centerMapRingHom _ (residue O) b' :
            MonoidAlgebra (ResidueField O) (Subgroup.normalizer (D : Set G))) =
          brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G))
            (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) →
        (heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G)).ncard =
          (heightZeroCharacters K p (residue O)
            (b' : MonoidAlgebra O (Subgroup.normalizer (D : Set G)))).ncard :=
  Iff.rfl

end Defs

section Block

variable {O K G : Type*} [CommRing O] [IsLocalRing O] [HenselianRing O (maximalIdeal O)] [Field K]
  [Algebra O K] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
  {b : Subalgebra.center O (MonoidAlgebra O G)}

/-! ### The height zero property -/

/-- **The height zero property may be checked on one defect group**, since the defect groups of a
block are conjugate. -/
theorem IsBlockIdempotent.blockHeightZeroProperty_iff (hb : IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup (ResidueField O) p
      (MonoidAlgebra.centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D) :
    BlockHeightZeroProperty K p b ↔
      (heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G) =
        blockCharacters K (b : MonoidAlgebra O G) ↔ IsMulCommutative D) := by
  refine ⟨fun h ↦ h D hD, fun h D' hD' ↦ h.trans ?_⟩
  obtain ⟨g, rfl⟩ := hb.centerMapRingHom_residue.isDefectGroup_conj hD hD'
  exact (Subgroup.equivSMul (MulAut.conj g) D).isMulCommutative

omit [HenselianRing O (maximalIdeal O)] [Fact p.Prime] [CharP (ResidueField O) p] [Finite G] in
/-- When the characters of a block all have height zero and its defect groups are abelian, the block
has the height zero property. -/
theorem blockHeightZeroProperty_of_forall_isMulCommutative
    (h : heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G) =
      blockCharacters K (b : MonoidAlgebra O G))
    (hD : ∀ D : Subgroup G, IsDefectGroup (ResidueField O) p
      (MonoidAlgebra.centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D →
        IsMulCommutative D) :
    BlockHeightZeroProperty K p b :=
  fun D hDb ↦ iff_of_true h (hD D hDb)

/-- **Defect zero.** When `K` splits `G`, a block of defect zero has the height zero property: its
defect group is trivial and its characters have height zero. -/
theorem IsBlockIdempotent.blockHeightZeroProperty_of_blockDefect_eq_zero [CharZero K]
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) (hb : IsBlockIdempotent b)
    (h : blockDefect p (MonoidAlgebra.centerMapRingHom G (residue O) b :
      MonoidAlgebra (ResidueField O) G) = 0) : BlockHeightZeroProperty K p b := by
  refine blockHeightZeroProperty_of_forall_isMulCommutative
    (heightZeroCharacters_eq_blockCharacters_of_blockDefect_eq_zero hK
      (by rwa [← coe_centerMapRingHom])) fun D hD ↦ ?_
  have hcard := hb.centerMapRingHom_residue.card_eq_pow_blockDefect hD
  rw [h, pow_zero] at hcard
  rw [Subgroup.eq_bot_of_card_eq D hcard]
  infer_instance

omit [HenselianRing O (maximalIdeal O)] [Fact p.Prime] [CharP (ResidueField O) p] in
/-- **Commutative groups.** When `K` splits the finite commutative group `G`, the blocks of `O[G]`
have the height zero property. -/
theorem blockHeightZeroProperty_of_isMulCommutative [CharZero K] [IsMulCommutative G]
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) :
    BlockHeightZeroProperty K p b :=
  blockHeightZeroProperty_of_forall_isMulCommutative
    (heightZeroCharacters_eq_blockCharacters_of_isMulCommutative hK) fun _ _ ↦ inferInstance

/-! ### The Alperin-McKay property -/

/-- **The Alperin-McKay property and Brauer's first main theorem.** If `k` splits the normalizer
`N_G(D)` of every defect group `D` of the block of `O[G]` with idempotent `b`, the block has the
Alperin-McKay property exactly when for each `D` it has as many characters of height zero as its
Brauer correspondent `TauCeti.brauerCorrespondenceLift`. -/
theorem IsBlockIdempotent.blockAlperinMcKayProperty_iff_brauerCorrespondenceLift
    (hb : IsBlockIdempotent b)
    (hk : ∀ D : Subgroup G, IsDefectGroup (ResidueField O) p
      (MonoidAlgebra.centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D →
      ∀ V : FDRep (ResidueField O) (Subgroup.normalizer (D : Set G)),
      Simple V → Module.finrank (ResidueField O) (V ⟶ V) = 1) :
    BlockAlperinMcKayProperty K p b ↔
      ∀ (D : Subgroup G) (hD : IsDefectGroup (ResidueField O) p
        (MonoidAlgebra.centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D),
        (heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G)).ncard =
          (heightZeroCharacters K p (residue O)
            ((brauerCorrespondenceLift (maximalIdeal O) p D (hk D hD) residue_surjective ker_residue
              ⟨b, hb, hD⟩).val :
                MonoidAlgebra O (Subgroup.normalizer (D : Set G)))).ncard := by
  refine forall₂_congr fun D hD ↦ ?_
  set c := brauerCorrespondenceLift (maximalIdeal O) p D (hk D hD) residue_surjective ker_residue
    ⟨b, hb, hD⟩
  have hc := coe_centerMapRingHom_brauerCorrespondenceLift_apply (maximalIdeal O) p D (hk D hD)
    residue_surjective ker_residue ⟨b, hb, hD⟩
  refine ⟨fun h ↦ h c.val c.property.1 hc, fun h b' hb' hbr ↦ ?_⟩
  -- a block of `O[N_G(D)]` is determined by its reduction
  obtain rfl : b' = c.val := (bijOn_centerMapRingHom_isBlockIdempotent (maximalIdeal O)
    residue_surjective ker_residue).injOn hb' c.property.1 (Subtype.ext (hbr.trans hc.symm))
  exact h

/-- **The Alperin-McKay property may be checked on one defect group** `D`, since the defect groups
of a block are conjugate and conjugation by `g` carries the Brauer correspondent at `D` to the one
at `gDg⁻¹`. -/
theorem IsBlockIdempotent.blockAlperinMcKayProperty_iff (hb : IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup (ResidueField O) p
      (MonoidAlgebra.centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D) :
    BlockAlperinMcKayProperty K p b ↔
      ∀ b' : Subalgebra.center O (MonoidAlgebra O (Subgroup.normalizer (D : Set G))),
        IsBlockIdempotent b' →
        (MonoidAlgebra.centerMapRingHom _ (residue O) b' :
            MonoidAlgebra (ResidueField O) (Subgroup.normalizer (D : Set G))) =
          brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G))
            (MonoidAlgebra.centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) →
        (heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G)).ncard =
          (heightZeroCharacters K p (residue O)
            (b' : MonoidAlgebra O (Subgroup.normalizer (D : Set G)))).ncard := by
  refine ⟨fun h ↦ h D hD, fun h D' hD' b' hb' hbr ↦ ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : G, D' = D.map (MulAut.conj g : G →* G) :=
    hb.centerMapRingHom_residue.isDefectGroup_conj hD hD'
  subst hg
  let σ := D.normalizerEquivMap (MulAut.conj g)
  set e := MonoidAlgebra.centerMapRingHom G (residue O) b
  -- `e_B` is central, so conjugation by `g` fixes it
  have he : MonoidAlgebra.domCongr (ResidueField O) (ResidueField O) (MulAut.conj g)
      (e : MonoidAlgebra (ResidueField O) G) = e := by
    rw [← conjRepresentation_apply]
    exact mem_conjInvariants_iff.1 (center_le_conjInvariants ⊤ e.property) g (Subgroup.mem_top g)
  -- hence the Brauer correspondent at `gDg⁻¹` is the transport of the one at `D`
  have hBr : brauerCorrespondent (Subgroup.centralizer_le_normalizer
      (D.map (MulAut.conj g : G →* G) : Set G)) (e : MonoidAlgebra (ResidueField O) G) =
        MonoidAlgebra.domCongr (ResidueField O) (ResidueField O) σ
          (brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G)) e) := by
    simpa only [he] using brauerCorrespondent_map_domCongr (D := D) (MulAut.conj g)
      (e : MonoidAlgebra (ResidueField O) G)
  -- the transport `c` of `b'` to `N_G(D)` reduces to the Brauer correspondent at `D`
  let c := Subalgebra.centerCongr (MonoidAlgebra.domCongr O O σ.symm) b'
  have hc : (c : MonoidAlgebra O (Subgroup.normalizer (D : Set G))) =
      MonoidAlgebra.domCongr O O σ.symm (b' : MonoidAlgebra O _) :=
    Subalgebra.centerCongr_apply_coe _ b'
  rw [h c (hb'.domCongr σ.symm) ?_, hc,
    hb'.centerMapRingHom_residue.ncard_heightZeroCharacters_domCongr]
  rw [coe_centerMapRingHom, hc, mapRingHom_domCongr, ← coe_centerMapRingHom, hbr, hBr,
    ← MonoidAlgebra.domCongr_symm, AlgEquiv.symm_apply_apply]

/-- **The Alperin-McKay property for a normal defect group.** If a block of `O[G]` has a defect
group `D` that is normal in `G`, then it has the Alperin-McKay property: here `N_G(D) = G`, and the
Brauer correspondent is the block itself, up to `G ≃* N_G(D)`. -/
theorem IsBlockIdempotent.blockAlperinMcKayProperty_of_normal (hb : IsBlockIdempotent b)
    {D : Subgroup G} [D.Normal]
    (hD : IsDefectGroup (ResidueField O) p
      (MonoidAlgebra.centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D) :
    BlockAlperinMcKayProperty K p b := by
  have hbk := hb.centerMapRingHom_residue
  refine (hb.blockAlperinMcKayProperty_iff hD).2 fun b' hb' hbr ↦ ?_
  let σ := Subgroup.normalizerEquivOfNormal D
  -- the coefficients of `e_B` vanish outside `C_G(D)`, so its Brauer correspondent is its transport
  -- along `G ≃* N_G(D)`, and `b'` is the transport of `b`
  rw [brauerCorrespondent_eq_domCongr_of_coeff_eq_zero fun g hg ↦
    coeff_eq_zero_of_notMem_centralizer_of_isPGroup hD.isPGroup
      (MonoidAlgebra.centerMapRingHom G (residue O) b).property hbk.isIdempotentElem_val hg] at hbr
  have hσ : (Subalgebra.centerCongr (MonoidAlgebra.domCongr O O σ) b :
      MonoidAlgebra O (Subgroup.normalizer (D : Set G))) =
        MonoidAlgebra.domCongr O O σ (b : MonoidAlgebra O G) :=
    Subalgebra.centerCongr_apply_coe _ b
  obtain rfl : b' = Subalgebra.centerCongr (MonoidAlgebra.domCongr O O σ) b := by
    refine (bijOn_centerMapRingHom_isBlockIdempotent (maximalIdeal O) residue_surjective
      ker_residue).injOn hb' (hb.domCongr σ) (Subtype.ext (hbr.trans ?_))
    rw [coe_centerMapRingHom, coe_centerMapRingHom, hσ, mapRingHom_domCongr]
  rw [hσ, hbk.ncard_heightZeroCharacters_domCongr]

/-- **Defect zero.** A block of defect zero has the Alperin-McKay property. -/
theorem IsBlockIdempotent.blockAlperinMcKayProperty_of_blockDefect_eq_zero
    (hb : IsBlockIdempotent b)
    (h : blockDefect p (MonoidAlgebra.centerMapRingHom G (residue O) b :
      MonoidAlgebra (ResidueField O) G) = 0) : BlockAlperinMcKayProperty K p b :=
  hb.blockAlperinMcKayProperty_of_normal (hb.centerMapRingHom_residue.blockDefect_eq_zero_iff.1 h)

/-- **`p`-groups.** The block of a finite `p`-group has the Alperin-McKay property. -/
theorem IsBlockIdempotent.blockAlperinMcKayProperty_of_isPGroup (hb : IsBlockIdempotent b)
    (hG : IsPGroup p G) : BlockAlperinMcKayProperty K p b := by
  obtain ⟨D, hD⟩ := hb.centerMapRingHom_residue.exists_isDefectGroup p
  -- the defect group contains the normal `p`-subgroup `G`
  have htop : ⊤ ≤ D := hb.centerMapRingHom_residue.le_of_isDefectGroup_of_isPGroup_of_normal
    (hG.to_subgroup ⊤) hD
  obtain rfl := top_le_iff.1 htop
  exact hb.blockAlperinMcKayProperty_of_normal hD

/-- **Commutative groups.** The blocks of a finite commutative group have the Alperin-McKay
property. -/
theorem IsBlockIdempotent.blockAlperinMcKayProperty_of_isMulCommutative [IsMulCommutative G]
    (hb : IsBlockIdempotent b) : BlockAlperinMcKayProperty K p b :=
  have ⟨_, hD⟩ := hb.centerMapRingHom_residue.exists_isDefectGroup p
  hb.blockAlperinMcKayProperty_of_normal hD

/-- **Groups of order prime to `p`.** If `p` does not divide `|G|` and `K` splits `G`, the blocks of
`O[G]` have defect zero, so have the height zero property and the Alperin-McKay property. -/
theorem IsBlockIdempotent.blockHeightZeroProperty_and_blockAlperinMcKayProperty_of_not_dvd
    [CharZero K] (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)
    (hb : IsBlockIdempotent b) (hG : ¬p ∣ Nat.card G) :
    BlockHeightZeroProperty K p b ∧ BlockAlperinMcKayProperty K p b := by
  have h : blockDefect p (MonoidAlgebra.centerMapRingHom G (residue O) b :
      MonoidAlgebra (ResidueField O) G) = 0 :=
    Nat.le_zero.1 ((blockDefect_le _).trans_eq (Nat.factorization_eq_zero_of_not_dvd hG))
  exact ⟨hb.blockHeightZeroProperty_of_blockDefect_eq_zero hK h,
    hb.blockAlperinMcKayProperty_of_blockDefect_eq_zero h⟩

end Block

/-! ### The two properties at a prime -/

universe u

/-- **Brauer's height zero property at `p`**: for every finite group `G` in `Type u`, with `e` its
exponent, every place `v` of `ℚ(ζ_e)` over `p` and every block `B` of `O[G]`, for `O` the valuation
ring of the completion `K` of `ℚ(ζ_e)` at `v`, all characters of `B` over `K` have height zero
exactly when the defect groups of `B` are abelian (Martínez, Conjecture 9.7, p. 60;
Malle-Navarro-Schaeffer Fry-Tiep, §1, p. 2). -/
def HeightZeroProperty (p : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G]
    (v : HeightOneSpectrum (𝓞 (complexField (Monoid.exponent G)))),
    (p : 𝓞 (complexField (Monoid.exponent G))) ∈ v.asIdeal →
    ∀ b : Subalgebra.center (v.adicCompletionIntegers (complexField (Monoid.exponent G)))
      (MonoidAlgebra (v.adicCompletionIntegers (complexField (Monoid.exponent G))) G),
      IsBlockIdempotent b →
        BlockHeightZeroProperty (v.adicCompletion (complexField (Monoid.exponent G))) p b

/-- **The Alperin-McKay property at `p`**: for every finite group `G` in `Type u`, with `e` its
exponent, every place `v` of `ℚ(ζ_e)` over `p` and every block `B` of `O[G]` with defect group `D`,
for `O` the valuation ring of the completion `K` of `ℚ(ζ_e)` at `v`, the block `B` and its Brauer
correspondent in `N_G(D)` have the same number of characters of height zero over `K` (Ruhstorfer,
Introduction; Martínez, Conjecture 9.9, p. 61). -/
def AlperinMcKayProperty (p : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G]
    (v : HeightOneSpectrum (𝓞 (complexField (Monoid.exponent G)))),
    (p : 𝓞 (complexField (Monoid.exponent G))) ∈ v.asIdeal →
    ∀ b : Subalgebra.center (v.adicCompletionIntegers (complexField (Monoid.exponent G)))
      (MonoidAlgebra (v.adicCompletionIntegers (complexField (Monoid.exponent G))) G),
      IsBlockIdempotent b →
        BlockAlperinMcKayProperty (v.adicCompletion (complexField (Monoid.exponent G))) p b

/-- The defining formula of `TauCeti.HeightZeroProperty`. -/
theorem heightZeroProperty_def (p : ℕ) : HeightZeroProperty.{u} p ↔
    ∀ (G : Type u) [Group G] [Finite G]
      (v : HeightOneSpectrum (𝓞 (complexField (Monoid.exponent G)))),
      (p : 𝓞 (complexField (Monoid.exponent G))) ∈ v.asIdeal →
      ∀ b : Subalgebra.center (v.adicCompletionIntegers (complexField (Monoid.exponent G)))
        (MonoidAlgebra (v.adicCompletionIntegers (complexField (Monoid.exponent G))) G),
        IsBlockIdempotent b →
          BlockHeightZeroProperty (v.adicCompletion (complexField (Monoid.exponent G))) p b :=
  Iff.rfl

/-- The defining formula of `TauCeti.AlperinMcKayProperty`. -/
theorem alperinMcKayProperty_def (p : ℕ) : AlperinMcKayProperty.{u} p ↔
    ∀ (G : Type u) [Group G] [Finite G]
      (v : HeightOneSpectrum (𝓞 (complexField (Monoid.exponent G)))),
      (p : 𝓞 (complexField (Monoid.exponent G))) ∈ v.asIdeal →
      ∀ b : Subalgebra.center (v.adicCompletionIntegers (complexField (Monoid.exponent G)))
        (MonoidAlgebra (v.adicCompletionIntegers (complexField (Monoid.exponent G))) G),
        IsBlockIdempotent b →
          BlockAlperinMcKayProperty (v.adicCompletion (complexField (Monoid.exponent G))) p b :=
  Iff.rfl

/-- **The Alperin-McKay property at `p` in terms of Brauer's first main theorem.** The completion of
`ℚ(ζ_e)` at a place over `p`, `e` the exponent of `G`, has a residue field splitting every subgroup
of `G`, so the Brauer correspondents in `TauCeti.AlperinMcKayProperty` are given by
`TauCeti.brauerCorrespondenceLift`. -/
theorem alperinMcKayProperty_iff_brauerCorrespondenceLift {p : ℕ} [Fact p.Prime] :
    AlperinMcKayProperty.{u} p ↔
      ∀ (G : Type u) [Group G] [Finite G]
        (v : HeightOneSpectrum (𝓞 (complexField (Monoid.exponent G))))
        (hv : (p : 𝓞 (complexField (Monoid.exponent G))) ∈ v.asIdeal),
        have := v.charP_residueField_adicCompletionIntegers
          (K := complexField (Monoid.exponent G)) p hv
        ∀ (b : Subalgebra.center (v.adicCompletionIntegers (complexField (Monoid.exponent G)))
          (MonoidAlgebra (v.adicCompletionIntegers (complexField (Monoid.exponent G))) G))
          (hb : IsBlockIdempotent b) (D : Subgroup G)
          (hD : IsDefectGroup
            (ResidueField (v.adicCompletionIntegers (complexField (Monoid.exponent G)))) p
            (centerMapRingHom G (residue _) b : MonoidAlgebra _ G) D),
          (heightZeroCharacters (v.adicCompletion (complexField (Monoid.exponent G))) p (residue _)
              (b : MonoidAlgebra
                (v.adicCompletionIntegers (complexField (Monoid.exponent G))) G)).ncard =
            (heightZeroCharacters (v.adicCompletion (complexField (Monoid.exponent G))) p
              (residue _)
              ((brauerCorrespondenceLift (maximalIdeal _) p D
                (finrank_end_eq_one_residueField_adicCompletionIntegers_of_isPrimitiveRoot
                  (complexField.isPrimitiveRoot_zeta _) (Monoid.exponent_dvd_of_monoidHom
                    (Subgroup.subtype _) (Subgroup.subtype_injective _)) v hv)
                residue_surjective ker_residue
                ⟨b, hb, hD⟩).val :
                  MonoidAlgebra (v.adicCompletionIntegers (complexField (Monoid.exponent G)))
                    (Subgroup.normalizer (D : Set G)))).ncard := by
  refine forall_congr' fun G ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun v hv ↦
    forall₂_congr fun b hb ↦ ?_
  have := v.charP_residueField_adicCompletionIntegers (K := complexField (Monoid.exponent G)) p hv
  exact hb.blockAlperinMcKayProperty_iff_brauerCorrespondenceLift fun D _ ↦
    finrank_end_eq_one_residueField_adicCompletionIntegers_of_isPrimitiveRoot
      (complexField.isPrimitiveRoot_zeta _) (Monoid.exponent_dvd_of_monoidHom
        (Subgroup.subtype _) (Subgroup.subtype_injective _)) v hv

end TauCeti
