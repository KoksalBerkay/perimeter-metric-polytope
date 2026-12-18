import Init
import Init.Data.AC

/-!
# Elementary certificates for the perimeter metric polytope

This file is deliberately dependency-free. The ordered-arithmetic laws
are explicit parameters (instantiated below for integers); no geometric
measure or entropy is defined here. The accompanying proof applies the
ordered-algebra result to real endpoints and supplies the analytic steps.
-/
namespace PerimeterMetric

universe u

class Laws (R : Type u) [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
    [LE R] [LT R] : Prop where
  addAssoc : ∀ (a b c : R), a+b+c = a+(b+c)
  addComm : ∀ (a b : R), a+b = b+a
  mulAssoc : ∀ (a b c : R), a*b*c = a*(b*c)
  mulComm : ∀ (a b : R), a*b = b*a
  zeroAdd : ∀ (a : R), 0+a = a
  zeroMul : ∀ (a : R), 0*a = 0
  oneMul : ∀ (a : R), 1*a = a
  mulAdd : ∀ (a b c : R), a*(b+c) = a*b+a*c
  leRefl : ∀ (a : R), a≤a
  leTrans : ∀ {a b c : R}, a≤b → b≤c → a≤c
  leAnti : ∀ {a b : R}, a≤b → b≤a → a=b
  leTotal : ∀ (a b : R), a≤b ∨ b≤a
  lt_iff : ∀ {a b : R}, a<b ↔ a≤b ∧ a≠b
  leAdd : ∀ (c : R) {a b : R}, a≤b → a+c≤b+c
  leAddCancel : ∀ (c : R) {a b : R}, a+c≤b+c → a≤b
  leMul : ∀ (c : R) {a b : R}, 0≤c → a≤b → c*a≤c*b
  leMulCancel : ∀ (c : R) {a b : R}, 0<c → c*a≤c*b → a≤b
  mulPos : ∀ {a b : R}, 0<a → 0<b → 0<a*b
  addDiff : ∀ {a b : R}, a≤b → ∃ d : R, 0≤d ∧ b=a+d
  zeroLtOne : (0:R)<1

instance : Laws Int where
  addAssoc := Int.add_assoc
  addComm := Int.add_comm
  mulAssoc := Int.mul_assoc
  mulComm := Int.mul_comm
  zeroAdd := Int.zero_add
  zeroMul := Int.zero_mul
  oneMul := Int.one_mul
  mulAdd := Int.mul_add
  leRefl := Int.le_refl
  leTrans := Int.le_trans
  leAnti := Int.le_antisymm
  leTotal := Int.le_total
  lt_iff := Int.lt_iff_le_and_ne
  leAdd := fun c {_ _} h => Int.add_le_add_right h c
  leAddCancel := fun _ {_ _} h => Int.le_of_add_le_add_right h
  leMul := fun _ {_ _} h g => Int.mul_le_mul_of_nonneg_left g h
  leMulCancel := fun _ {_ _} h g => Int.le_of_mul_le_mul_left g h
  mulPos := Int.mul_pos
  addDiff {a b} h := ⟨b-a, by omega, by omega⟩
  zeroLtOne := by decide

variable {R : Type u} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
    [LE R] [LT R] [Laws R]

local instance : Std.Associative (fun (a b : R) => a+b) := ⟨Laws.addAssoc⟩
local instance : Std.Commutative (fun (a b : R) => a+b) := ⟨Laws.addComm⟩
local instance : Std.Associative (fun (a b : R) => a*b) := ⟨Laws.mulAssoc⟩
local instance : Std.Commutative (fun (a b : R) => a*b) := ⟨Laws.mulComm⟩
local instance : Trans (fun (a b : R) => a≤b) (fun (a b : R) => a≤b)
    (fun (a b : R) => a≤b) := ⟨Laws.leTrans⟩

theorem add_zero (a : R) : a+0=a := by rw [Laws.addComm, Laws.zeroAdd]
theorem mul_zero (a : R) : a*0=0 := by rw [Laws.mulComm, Laws.zeroMul]
theorem mul_one (a : R) : a*1=a := by rw [Laws.mulComm, Laws.oneMul]

theorem add_mul (a b c : R) : (a+b)*c=a*c+b*c := by
  rw [Laws.mulComm (a+b), Laws.mulAdd, Laws.mulComm c a, Laws.mulComm c b]

theorem add_le_add_left (c : R) {a b : R} (h : a≤b) : c+a≤c+b := by
  simpa only [Laws.addComm c] using Laws.leAdd c h

theorem add_le_add {a b c d : R} (h : a≤b) (j : c≤d) : a+c≤b+d :=
  Laws.leTrans (Laws.leAdd c h) (add_le_add_left b j)

theorem add_nonneg {a b : R} (h : 0≤a) (j : 0≤b) : 0≤a+b := by
  simpa only [Laws.zeroAdd] using add_le_add h j

theorem mul_nonneg {a b : R} (h : 0≤a) (j : 0≤b) : 0≤a*b := by
  simpa only [mul_zero] using Laws.leMul a h j

theorem le_add_right_nonneg (a : R) {b : R} (h : 0≤b) : a≤a+b := by
  simpa only [add_zero] using add_le_add_left a h

theorem le_add_left_nonneg (a : R) {b : R} (h : 0≤b) : a≤b+a := by
  simpa only [Laws.zeroAdd] using Laws.leAdd a h

theorem le_add_self (a : R) (h : 0≤a) : a≤a+a := le_add_right_nonneg a h

theorem mul_le_mul {a b c d : R} (h : a≤b) (j : c≤d)
    (hc : 0≤c) (hb : 0≤b) : a*c≤b*d := by
  calc
    a*c = c*a := Laws.mulComm _ _
    _ ≤ c*b := Laws.leMul c hc h
    _ = b*c := Laws.mulComm _ _
    _ ≤ b*d := Laws.leMul b hb j

theorem cube_nonneg {a : R} (h : 0≤a) : 0≤a*a*a :=
  mul_nonneg (mul_nonneg h h) h

def cube (a : R) : R := a*a*a

def three : R := 1+1+1
def six : R := (three : R)+three

theorem one_nonneg : (0:R)≤1 := (Laws.lt_iff.mp Laws.zeroLtOne).1

theorem three_pos : (0:R)<three := by
  have h : (1:R) ≤ three := by
    unfold three
    exact Laws.leTrans (le_add_self 1 one_nonneg)
      (le_add_right_nonneg _ one_nonneg)
  refine Laws.lt_iff.mpr ⟨Laws.leTrans one_nonneg h, ?_⟩
  intro hn
  rw [← hn] at h
  exact (Laws.lt_iff.mp (Laws.zeroLtOne : (0:R)<1)).2 (Laws.leAnti one_nonneg h)

theorem cube_mono {a b : R} (ha : 0≤a) (h : a≤b) : cube a≤cube b := by
  have hb := Laws.leTrans ha h
  exact mul_le_mul (mul_le_mul h h ha hb) h ha (mul_nonneg hb hb)

theorem cube_inj_nonneg {a b : R} (ha : 0≤a) (hb : 0≤b)
    (h : cube a=cube b) : a=b := by
  have oneWay : ∀ (x y : R), 0≤x → 0≤y → x≤y → cube x=cube y → y≤x := by
    intro x y hx hy hxy hcube
    by_cases h0 : y=0
    · simpa only [h0] using hx
    · have hpos : 0<y := Laws.lt_iff.mpr ⟨hy, fun he => h0 he.symm⟩
      apply Laws.leMulCancel (y*y) (Laws.mulPos hpos hpos)
      calc
        (y*y)*y = cube y := rfl
        _ = cube x := hcube.symm
        _ ≤ (y*y)*x := mul_le_mul (mul_le_mul hxy hxy hx hy)
          (Laws.leRefl x) hx (mul_nonneg hy hy)
  rcases Laws.leTotal a b with hab | hba
  · exact Laws.leAnti hab (oneWay a b ha hb hab h)
  · exact Laws.leAnti (oneWay b a hb ha hba h.symm) hba

/-- A subtraction-free sorted-coordinate AM-GM identity. -/
theorem amgm_squared_gaps_identity (x u v : R) :
    cube (x+(x+u)+(x+u+v)) =
      cube (three : R)*(x*(x+u)*(x+u+v))+
        (((three : R)*three)*x*(u*u+u*v+v*v)+cube (u+u+v)) := by
  simp only [cube, three, Laws.mulAdd, add_mul, Laws.oneMul, mul_one]
  ac_rfl

/-- Cube-cleared three-variable AM-GM, including the equality case. -/
def AMGM (x y z : R) : Prop :=
  cube (three : R)*(x*y*z) ≤ cube (x+y+z) ∧
  (cube (x+y+z) ≤ cube (three : R)*(x*y*z) → x=y ∧ y=z)

theorem amgm_sorted (x y z : R) (hx : 0≤x) (hxy : x≤y) (hyz : y≤z) :
    AMGM x y z := by
  obtain ⟨u, hu, h_u⟩ := Laws.addDiff hxy
  obtain ⟨v, hv, h_v⟩ := Laws.addDiff hyz
  rw [h_v,h_u]
  unfold AMGM
  rw [amgm_squared_gaps_identity]
  let A := cube (three : R)*(x*(x+u)*(x+u+v))
  let B := ((three : R)*three)*x*(u*u+u*v+v*v)
  let C := cube (u+u+v)
  change A ≤ A+(B+C) ∧ (A+(B+C) ≤ A → x=x+u ∧ x+u=x+u+v)
  have th := (Laws.lt_iff.mp (three_pos : (0:R)<three)).1
  have hb : 0≤B := mul_nonneg (mul_nonneg (mul_nonneg th th) hx)
    (add_nonneg (add_nonneg (mul_nonneg hu hu) (mul_nonneg hu hv)) (mul_nonneg hv hv))
  have hs : 0≤u+u+v := add_nonneg (add_nonneg hu hu) hv
  have hc : 0≤C := cube_nonneg hs
  refine ⟨le_add_right_nonneg _ (add_nonneg hb hc), ?_⟩
  intro h
  have hBC : B+C≤0 := by
    apply Laws.leAddCancel A
    simpa only [Laws.zeroAdd, Laws.addComm (B+C) A] using h
  have hc0 : C≤0 := Laws.leTrans (le_add_left_nonneg C hb) hBC
  have hz0 : u+u+v=0 := by
    by_cases h0 : u+u+v=0
    · exact h0
    · have ht : 0<u+u+v := Laws.lt_iff.mpr ⟨hs, fun e => h0 e.symm⟩
      have ht3 : 0<C := Laws.mulPos (Laws.mulPos ht ht) ht
      exact False.elim ((Laws.lt_iff.mp ht3).2 (Laws.leAnti hc hc0))
  have hup : u≤u+u+v := Laws.leTrans (le_add_self u hu)
    (le_add_right_nonneg _ hv)
  have hvp : v≤u+u+v := le_add_left_nonneg v (add_nonneg hu hu)
  rw [hz0] at hup hvp
  have eU : u=0 := Laws.leAnti hup hu
  have eV : v=0 := Laws.leAnti hvp hv
  simp only [eU,eV,add_zero,and_self]

theorem amgm_swap (a b c : R) (h : AMGM a b c) : AMGM b a c := by
  unfold AMGM at h ⊢
  have he : b+a+c = a+b+c := by ac_rfl
  have hp : b*a*c = a*b*c := by ac_rfl
  rw [he,hp]
  refine ⟨h.1, ?_⟩
  intro h'
  obtain ⟨hab,hbc⟩ := h.2 h'
  exact ⟨hab.symm,hab.trans hbc⟩

theorem amgm_rotate (a b c : R) (h : AMGM a b c) : AMGM b c a := by
  unfold AMGM at h ⊢
  have he : b+c+a = a+b+c := by ac_rfl
  have hp : b*c*a = a*b*c := by ac_rfl
  rw [he,hp]
  refine ⟨h.1, ?_⟩
  intro h'
  obtain ⟨hab,hbc⟩ := h.2 h'
  exact ⟨hbc,(hab.trans hbc).symm⟩

theorem three_amgm (a b c : R) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    AMGM a b c := by
  rcases Laws.leTotal a b with hab|hba
  · rcases Laws.leTotal b c with hbc|hcb
    · exact amgm_sorted a b c ha hab hbc
    · rcases Laws.leTotal a c with hac|hca
      · exact amgm_rotate _ _ _ (amgm_swap _ _ _ (amgm_sorted a c b ha hac hcb))
      · exact amgm_rotate _ _ _ (amgm_sorted c a b hc hca hab)
  · rcases Laws.leTotal a c with hac|hca
    · exact amgm_swap _ _ _ (amgm_sorted b a c hb hba hac)
    · rcases Laws.leTotal b c with hbc|hcb
      · exact amgm_rotate _ _ _ (amgm_rotate _ _ _ (amgm_sorted b c a hb hbc hca))
      · exact amgm_swap _ _ _ (amgm_rotate _ _ _ (amgm_sorted c b a hc hcb hba))

/-! ## The four facets and the maximal box -/

structure Triple (α : Type u) where
  x : α
  y : α
  z : α

def total (t : Triple R) : R := t.x+t.y+t.z
def volumeProduct (w : Triple R) : R := w.x*w.y*w.z

def CoordLE (a b : Triple R) : Prop := a.x≤b.x ∧ a.y≤b.y ∧ a.z≤b.z

def PerimeterTriangle (P : R) (a : Triple R) : Prop :=
  a.x≤a.y+a.z ∧ a.y≤a.x+a.z ∧ a.z≤a.x+a.y ∧ total a≤P

def FourCorners (P : R) (a b : Triple R) : Prop :=
  b.x≤a.y+a.z ∧ b.y≤a.x+a.z ∧ b.z≤a.x+a.y ∧ total b≤P

def Widths (a b w : Triple R) : Prop :=
  a.x+w.x=b.x ∧ a.y+w.y=b.y ∧ a.z+w.z=b.z

theorem total_le_total {a b : Triple R} (h : CoordLE a b) : total a≤total b :=
  add_le_add (add_le_add h.1 h.2.1) h.2.2

/-- A nonempty axis-parallel box obeys all four facets iff the four
    coordinatewise adverse-corner tests hold. -/
theorem box_iff_four_corners (P : R) (a b : Triple R) (h : CoordLE a b) :
    (∀ x : Triple R, CoordLE a x → CoordLE x b → PerimeterTriangle P x)
      ↔ FourCorners P a b := by
  constructor
  · intro hbox
    have h₁ := hbox ⟨b.x,a.y,a.z⟩
      ⟨h.1,Laws.leRefl a.y,Laws.leRefl a.z⟩
      ⟨Laws.leRefl b.x,h.2.1,h.2.2⟩
    have h₂ := hbox ⟨a.x,b.y,a.z⟩
      ⟨Laws.leRefl a.x,h.2.1,Laws.leRefl a.z⟩
      ⟨h.1,Laws.leRefl b.y,h.2.2⟩
    have h₃ := hbox ⟨a.x,a.y,b.z⟩
      ⟨Laws.leRefl a.x,Laws.leRefl a.y,h.2.2⟩
      ⟨h.1,h.2.1,Laws.leRefl b.z⟩
    have h₄ := hbox b h ⟨Laws.leRefl _,Laws.leRefl _,Laws.leRefl _⟩
    exact ⟨h₁.1,h₂.2.1,h₃.2.2.1,h₄.2.2.2⟩
  · intro hf x ha hb
    exact ⟨
      Laws.leTrans (Laws.leTrans hb.1 hf.1) (add_le_add ha.2.1 ha.2.2),
      Laws.leTrans (Laws.leTrans hb.2.1 hf.2.1) (add_le_add ha.1 ha.2.2),
      Laws.leTrans (Laws.leTrans hb.2.2 hf.2.2.1) (add_le_add ha.1 ha.2.1),
      Laws.leTrans (total_le_total hb) hf.2.2.2⟩

theorem width_totals (a b w : Triple R) (h : Widths a b w) :
    total a+total w=total b := by
  unfold total
  calc
    (a.x+a.y+a.z)+(w.x+w.y+w.z) =
      (a.x+w.x)+(a.y+w.y)+(a.z+w.z) := by ac_rfl
    _ = _ := by rw [h.1,h.2.1,h.2.2]

/-- Summing the three triangle facets and the perimeter facet. -/
theorem double_width_sum (P : R) (a b w : Triple R) (h : FourCorners P a b)
    (hw : Widths a b w) : total w+total w≤P := by
  have hB : total b≤total a+total a := by
    calc
      total b ≤ (a.y+a.z)+(a.x+a.z)+(a.x+a.y) :=
        add_le_add (add_le_add h.1 h.2.1) h.2.2.1
      _ = total a+total a := by unfold total; ac_rfl
  have hW : total w≤total a := by
    apply Laws.leAddCancel (total a)
    simpa only [Laws.addComm (total w),width_totals a b w hw] using hB
  calc
    total w+total w ≤ total a+total w := Laws.leAdd _ hW
    _ = total b := width_totals a b w hw
    _ ≤ P := h.2.2.2

theorem first_center_slack (P : R) (a b w : Triple R) (h : FourCorners P a b)
    (hw : Widths a b w) :
    total w≤a.x+b.x ∧ (a.x+b.x)+total w≤P := by
  have j : w.y+w.z≤a.x+a.x := by
    apply Laws.leAddCancel (a.y+a.z)
    calc
      w.y+w.z+(a.y+a.z) = (a.y+w.y)+(a.z+w.z) := by ac_rfl
      _ = b.y+b.z := by rw [hw.2.1,hw.2.2]
      _ ≤ (a.x+a.z)+(a.x+a.y) := add_le_add h.2.1 h.2.2.1
      _ = (a.x+a.x)+(a.y+a.z) := by ac_rfl
  constructor
  · calc
      total w = (w.y+w.z)+w.x := by unfold total; ac_rfl
      _ ≤ (a.x+a.x)+w.x := Laws.leAdd _ j
      _ = a.x+(a.x+w.x) := Laws.addAssoc _ _ _
      _ = a.x+b.x := by rw [hw.1]
  · have j' := Laws.leAdd (b.x+(w.y+w.z)) h.1
    calc
      (a.x+b.x)+total w = (a.x+w.x)+(b.x+(w.y+w.z)) := by unfold total; ac_rfl
      _ = b.x+(b.x+(w.y+w.z)) := by rw [hw.1]
      _ ≤ (a.y+a.z)+(b.x+(w.y+w.z)) := j'
      _ = b.x+(a.y+w.y)+(a.z+w.z) := by ac_rfl
      _ = total b := by unfold total; rw [hw.2.1,hw.2.2]
      _ ≤ P := h.2.2.2

def rotate (a : Triple R) : Triple R := ⟨a.y,a.z,a.x⟩

theorem rotate_total (a : Triple R) : total (rotate a)=total a := by
  unfold total rotate
  dsimp
  ac_rfl

theorem rotate_corners {P : R} {a b : Triple R} (h : FourCorners P a b) :
    FourCorners P (rotate a) (rotate b) := by
  refine ⟨?_,?_,h.1,?_⟩
  · change b.y≤a.z+a.x
    simpa only [Laws.addComm a.z a.x] using h.2.1
  · change b.z≤a.y+a.x
    simpa only [Laws.addComm a.y a.x] using h.2.2.1
  · rw [rotate_total]
    exact h.2.2.2

omit [Mul R] [OfNat R 0] [OfNat R 1] [LE R] [LT R] [Laws R] in
theorem rotate_widths {a b w : Triple R} (h : Widths a b w) :
    Widths (rotate a) (rotate b) (rotate w) := ⟨h.2.1,h.2.2,h.1⟩

/-- Each doubled center is between the width sum and its complementary
    perimeter slack. This works even for a non-maximizing fitting box. -/
theorem center_slack (P : R) (a b w : Triple R) (h : FourCorners P a b)
    (hw : Widths a b w) :
    (total w≤a.x+b.x ∧ (a.x+b.x)+total w≤P) ∧
    (total w≤a.y+b.y ∧ (a.y+b.y)+total w≤P) ∧
    (total w≤a.z+b.z ∧ (a.z+b.z)+total w≤P) := by
  refine ⟨first_center_slack P a b w h hw,?_,?_⟩
  · have j := first_center_slack P _ _ _ (rotate_corners h) (rotate_widths hw)
    rw [rotate_total] at j
    exact j
  · have j := first_center_slack P _ _ _ (rotate_corners (rotate_corners h))
      (rotate_widths (rotate_widths hw))
    rw [rotate_total,rotate_total] at j
    exact j

theorem double_le_cancel {a b : R} (h : a+a≤b+b) : a≤b := by
  have hh : (1:R) ≤ 1+1 := le_add_self 1 one_nonneg
  have hp : (0:R)<1+1 := by
    refine Laws.lt_iff.mpr ⟨Laws.leTrans one_nonneg hh, ?_⟩
    intro e
    rw [← e] at hh
    exact (Laws.lt_iff.mp (Laws.zeroLtOne : (0:R)<1)).2 (Laws.leAnti one_nonneg hh)
  apply Laws.leMulCancel (1+1) hp
  simpa only [add_mul,Laws.oneMul] using h

def nonnegWidths (w : Triple R) : Prop := 0≤w.x ∧ 0≤w.y ∧ 0≤w.z

/-- Coordinates here are scaled by three: cap six, maximizing unit
    widths. Thus the original scale has maximal product of widths 1/27. -/
theorem max_box_volume (a b w : Triple R) (hf : FourCorners six a b)
    (hw : Widths a b w) (hn : nonnegWidths w) :
    volumeProduct w≤1 := by
  have m : total w≤three := double_le_cancel (double_width_sum six a b w hf hw)
  have h0 := add_nonneg (add_nonneg hn.1 hn.2.1) hn.2.2
  have hA := (three_amgm w.x w.y w.z hn.1 hn.2.1 hn.2.2).1
  have h3 := (three_pos : (0:R)<three)
  apply Laws.leMulCancel (cube (three : R)) (Laws.mulPos (Laws.mulPos h3 h3) h3)
  rw [mul_one]
  exact Laws.leTrans hA (cube_mono h0 m)

theorem one_two_corners :
    FourCorners (six : R) ⟨1,1,1⟩ ⟨1+1,1+1,1+1⟩ := by
  refine ⟨Laws.leRefl _,Laws.leRefl _,Laws.leRefl _,?_⟩
  have h : total (⟨1+1,1+1,1+1⟩ : Triple R)=six := by
    unfold total six three
    dsimp
    ac_rfl
  rw [h]
  exact Laws.leRefl _

/-- Equality in the width product forces the unique inscribed cube. -/
theorem unique_max_box (a b w : Triple R) (hf : FourCorners six a b)
    (hw : Widths a b w) (hn : nonnegWidths w) (hit : volumeProduct w=1) :
    a=⟨1,1,1⟩ ∧ b=⟨1+1,1+1,1+1⟩ := by
  have hsum : total w≤three := double_le_cancel (double_width_sum six a b w hf hw)
  have hw0 : 0≤total w := add_nonneg (add_nonneg hn.1 hn.2.1) hn.2.2
  have hA := three_amgm w.x w.y w.z hn.1 hn.2.1 hn.2.2
  have hG := cube_mono hw0 hsum
  obtain ⟨hxy,hyz⟩ := hA.2 (by
    change cube (total w)≤cube (three : R)*volumeProduct w
    rw [hit,mul_one]
    exact hG)
  have hz : w.z=w.x := (hxy.trans hyz).symm
  have hy : w.y=w.x := hxy.symm
  have hPow : cube w.x=cube (1:R) := by
    simp only [cube,Laws.oneMul]
    unfold volumeProduct at hit
    rwa [hy,hz] at hit
  have hx : w.x=1 := cube_inj_nonneg hn.1 one_nonneg hPow
  have ww : w=⟨1,1,1⟩ := by
    cases w
    simp_all only
  have hwSum : total w=three := by rw [ww]; rfl
  have allC := center_slack six a b w hf hw
  have c₁ : a.x+b.x=three := Laws.leAnti
    (Laws.leAddCancel three (by simpa only [hwSum,six] using allC.1.2))
    (by simpa only [hwSum] using allC.1.1)
  have c₂ : a.y+b.y=three := Laws.leAnti
    (Laws.leAddCancel three (by simpa only [hwSum,six] using allC.2.1.2))
    (by simpa only [hwSum] using allC.2.1.1)
  have c₃ : a.z+b.z=three := Laws.leAnti
    (Laws.leAddCancel three (by simpa only [hwSum,six] using allC.2.2.2))
    (by simpa only [hwSum] using allC.2.2.1)
  rw [ww] at hw
  have b₁ : a.x+1=b.x := hw.1
  have b₂ : a.y+1=b.y := hw.2.1
  have b₃ : a.z+1=b.z := hw.2.2
  have solveCenter (aa bb : R) (hbb : aa+1=bb) (hcc : aa+bb=three) : aa=1 := by
    have hs : aa+aa+1=(1:R)+1+1 := by
      rw [Laws.addAssoc,hbb,hcc]
      rfl
    have e : aa+aa=(1:R)+1 := Laws.leAnti
      (Laws.leAddCancel 1 (by rw [hs]; exact Laws.leRefl _))
      (Laws.leAddCancel 1 (by rw [hs]; exact Laws.leRefl _))
    exact Laws.leAnti (double_le_cancel
      (by rw [e]; exact Laws.leRefl _))
      (double_le_cancel (by rw [e]; exact Laws.leRefl _))
  have a₁ := solveCenter a.x b.x b₁ c₁
  have a₂ := solveCenter a.y b.y b₂ c₂
  have a₃ := solveCenter a.z b.z b₃ c₃
  rw [a₁] at b₁
  rw [a₂] at b₂
  rw [a₃] at b₃
  constructor
  · cases a
    simpa only [Triple.mk.injEq] using And.intro a₁ (And.intro a₂ a₃)
  · cases b
    simpa only [Triple.mk.injEq] using And.intro b₁.symm (And.intro b₂.symm b₃.symm)

/-! ## Finite endpoint palettes

The lists are strictly increasing to represent sets, not multisets.
A point palette uses its actual endpoints; a complete-cell palette
uses the lower endpoint of its least index and the upper endpoint of
its greatest index. A continuous cell gives its endpoints as limits,
since the four facets are closed inequalities.
-/

def Increasing : List Int → Prop
  | [] => True
  | i::is => (∀ j ∈ is, i<j) ∧ Increasing is

theorem point_list_count (l : List Int) (lo hi : Int) (hle : lo≤hi)
    (hs : Increasing l) (h : ∀ i ∈ l, lo≤i ∧ i≤hi) :
    (l.length : Int)≤hi-lo+1 := by
  induction l generalizing lo with
  | nil => simp only [List.length_nil]; omega
  | cons i is ih =>
    have i_b := h i List.mem_cons_self
    cases is with
    | nil =>
      simp only [List.length_cons,List.length_nil]
      omega
    | cons j js =>
      have inc := hs.1
      have j_b := h j (List.mem_cons_of_mem i List.mem_cons_self)
      have i_j := inc j List.mem_cons_self
      have lo_h : i+1≤hi := by omega
      have bh : ∀ k ∈ j::js, i+1≤k ∧ k≤hi := by
        intro k hk
        have h₁ := inc k hk
        have h₂ := h k (List.mem_cons_of_mem i hk)
        omega
      have tail := ih (i+1) lo_h hs.2 bh
      simp only [List.length_cons] at tail ⊢
      omega

theorem increasing_extrema (l : List Int) (hs : Increasing l) (ne : l≠[]) :
    ∃ a b : Int, a≤b ∧ a∈l ∧ b∈l ∧ ∀ i ∈ l, a≤i ∧ i≤b := by
  induction l with
  | nil => exact False.elim (ne rfl)
  | cons a is ih =>
    by_cases h0 : is=[]
    · subst is
      refine ⟨a,a,Int.le_refl _,List.mem_cons_self,List.mem_cons_self,?_⟩
      intro i hi
      have he : i=a := by simpa using hi
      omega
    · obtain ⟨b,c,_,_,hc,hr⟩ := ih hs.2 h0
      have hac := hs.1 c hc
      refine ⟨a,c,by omega,List.mem_cons_self,List.mem_cons_of_mem _ hc,?_⟩
      intro i hi
      cases hi with
      | head => omega
      | tail _ ht =>
        have hi' := hs.1 i ht
        have hc' := (hr i ht).2
        omega

structure Palettes where
  x : List Int
  y : List Int
  z : List Int

def PalettesSorted (S : Palettes) : Prop :=
  Increasing S.x ∧ Increasing S.y ∧ Increasing S.z

def PalettesNonempty (S : Palettes) : Prop := S.x≠[] ∧ S.y≠[] ∧ S.z≠[]

def counts (S : Palettes) : Triple Int :=
  ⟨(S.x.length : Int),(S.y.length : Int),(S.z.length : Int)⟩

def Endpoint (l : List Int) (x : Int) : Prop := x∈l ∨ ∃ i : Int, i∈l ∧ x=i+1

def CartesianFit (P : Int) (A B C : Int→Prop) : Prop :=
  ∀ x y z, A x → B y → C z → PerimeterTriangle P (⟨x,y,z⟩ : Triple Int)

theorem endpoints_force_corners (P : Int) (a b : Triple Int)
    (A B C : Int→Prop)
    (h : CartesianFit P A B C)
    (ha : A a.x ∧ B a.y ∧ C a.z) (hb : A b.x ∧ B b.y ∧ C b.z) :
    FourCorners P a b :=
  ⟨(h b.x a.y a.z hb.1 ha.2.1 ha.2.2).1,
   (h a.x b.y a.z ha.1 hb.2.1 ha.2.2).2.1,
   (h a.x a.y b.z ha.1 ha.2.1 hb.2.2).2.2.1,
   (h b.x b.y b.z hb.1 hb.2.1 hb.2.2).2.2.2⟩

theorem palette_count_product (S : Palettes) (m : Int) (h : total (counts S)≤m) :
    27*volumeProduct (counts S)≤cube m := by
  have hx : 0≤(S.x.length : Int) := by omega
  have hy : 0≤(S.y.length : Int) := by omega
  have hz : 0≤(S.z.length : Int) := by omega
  change cube (three : Int)*volumeProduct (counts S)≤cube m
  exact Laws.leTrans (three_amgm _ _ _ hx hy hz).1
    (cube_mono (add_nonneg (add_nonneg hx hy) hz) h)

/-- For point palettes the inclusive end labels contribute one extra
    unit of count per coordinate. `m` is the grid denominator at cap 2. -/
theorem point_palette_bound (S : Palettes) (m : Int) (hs : PalettesSorted S)
    (hn : PalettesNonempty S)
    (h : CartesianFit (m+m) (fun x => x∈S.x) (fun y => y∈S.y) (fun z => z∈S.z)) :
    total (counts S)≤m+3 ∧ 27*volumeProduct (counts S)≤cube (m+3) := by
  obtain ⟨a,b,hab,ha,hb,hx⟩ := increasing_extrema S.x hs.1 hn.1
  obtain ⟨c,d,hcd,hc,hd,hy⟩ := increasing_extrema S.y hs.2.1 hn.2.1
  obtain ⟨e,f,hef,he,hf,hz⟩ := increasing_extrema S.z hs.2.2 hn.2.2
  have hcx := point_list_count S.x a b hab hs.1 hx
  have hcy := point_list_count S.y c d hcd hs.2.1 hy
  have hcz := point_list_count S.z e f hef hs.2.2 hz
  have hCorners := endpoints_force_corners (m+m) ⟨a,c,e⟩ ⟨b,d,f⟩ _ _ _ h
    ⟨ha,hc,he⟩ ⟨hb,hd,hf⟩
  have hW : Widths (⟨a,c,e⟩ : Triple Int) ⟨b,d,f⟩ ⟨b-a,d-c,f-e⟩ :=
    ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
  have hsum := double_width_sum (m+m) _ _ _ hCorners hW
  have hcount : total (counts S)≤m+3 := by
    simp only [total,counts] at hsum ⊢
    omega
  exact ⟨hcount,palette_count_product S (m+3) hcount⟩

/-- Complete cells count only once per unit interval: the extra endpoint
    used in the facet tests exactly removes the point-palette +3. -/
theorem cell_palette_bound (S : Palettes) (m : Int) (hs : PalettesSorted S)
    (hn : PalettesNonempty S)
    (h : CartesianFit (m+m) (Endpoint S.x) (Endpoint S.y) (Endpoint S.z)) :
    total (counts S)≤m ∧ 27*volumeProduct (counts S)≤cube m := by
  obtain ⟨a,b,hab,ha,hb,hx⟩ := increasing_extrema S.x hs.1 hn.1
  obtain ⟨c,d,hcd,hc,hd,hy⟩ := increasing_extrema S.y hs.2.1 hn.2.1
  obtain ⟨e,f,hef,he,hf,hz⟩ := increasing_extrema S.z hs.2.2 hn.2.2
  have hcx := point_list_count S.x a b hab hs.1 hx
  have hcy := point_list_count S.y c d hcd hs.2.1 hy
  have hcz := point_list_count S.z e f hef hs.2.2 hz
  have hCorners := endpoints_force_corners (m+m) ⟨a,c,e⟩ ⟨b+1,d+1,f+1⟩ _ _ _ h
    ⟨Or.inl ha,Or.inl hc,Or.inl he⟩
    ⟨Or.inr ⟨b,hb,rfl⟩,Or.inr ⟨d,hd,rfl⟩,Or.inr ⟨f,hf,rfl⟩⟩
  have hW : Widths (⟨a,c,e⟩ : Triple Int) ⟨b+1,d+1,f+1⟩ ⟨b+1-a,d+1-c,f+1-e⟩ :=
    ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
  have hsum := double_width_sum (m+m) _ _ _ hCorners hW
  have hcount : total (counts S)≤m := by
    simp only [total,counts] at hsum ⊢
    omega
  exact ⟨hcount,palette_count_product S m hcount⟩

/-! ## The four forbidden corners in one expanded box -/

inductive Corner where
  | perimeter
  | xFace
  | yFace
  | zFace
  deriving DecidableEq

def cornerGap (l h : Triple R) : Corner → R
  | .perimeter => h.x+h.y+h.z
  | .xFace => h.x+l.y+l.z
  | .yFace => l.x+h.y+l.z
  | .zFace => l.x+l.y+h.z

def Complementary (w : R) (l h : Triple R) : Prop :=
  l.x+h.x=w ∧ l.y+h.y=w ∧ l.z+h.z=w

/-- Two distinct forbidden corner patterns differ on exactly two
    coordinates. Their combined gap is at least twice the side length. -/
theorem corner_pair_gap (w : R) (l h : Triple R)
    (hl : nonnegWidths l) (hh : nonnegWidths h) (hx : Complementary w l h)
    (C D : Corner) (hne : C≠D) :
    w+w≤cornerGap l h C+cornerGap l h D := by
  cases C <;> cases D
  · exact False.elim (hne rfl)
  · have j : cornerGap l h .perimeter+cornerGap l h .xFace =
        (w+w)+(h.x+h.x) := by
      calc
        _ = (l.y+h.y)+(l.z+h.z)+(h.x+h.x) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.2.1,hx.2.2]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hh.1 hh.1)
  · have j : cornerGap l h .perimeter+cornerGap l h .yFace =
        (w+w)+(h.y+h.y) := by
      calc
        _ = (l.x+h.x)+(l.z+h.z)+(h.y+h.y) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.1,hx.2.2]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hh.2.1 hh.2.1)
  · have j : cornerGap l h .perimeter+cornerGap l h .zFace =
        (w+w)+(h.z+h.z) := by
      calc
        _ = (l.x+h.x)+(l.y+h.y)+(h.z+h.z) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.1,hx.2.1]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hh.2.2 hh.2.2)
  · have j : cornerGap l h .xFace+cornerGap l h .perimeter =
        (w+w)+(h.x+h.x) := by
      calc
        _ = (l.y+h.y)+(l.z+h.z)+(h.x+h.x) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.2.1,hx.2.2]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hh.1 hh.1)
  · exact False.elim (hne rfl)
  · have j : cornerGap l h .xFace+cornerGap l h .yFace =
        (w+w)+(l.z+l.z) := by
      calc
        _ = (l.x+h.x)+(l.y+h.y)+(l.z+l.z) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.1,hx.2.1]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hl.2.2 hl.2.2)
  · have j : cornerGap l h .xFace+cornerGap l h .zFace =
        (w+w)+(l.y+l.y) := by
      calc
        _ = (l.x+h.x)+(l.z+h.z)+(l.y+l.y) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.1,hx.2.2]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hl.2.1 hl.2.1)
  · have j : cornerGap l h .yFace+cornerGap l h .perimeter =
        (w+w)+(h.y+h.y) := by
      calc
        _ = (l.x+h.x)+(l.z+h.z)+(h.y+h.y) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.1,hx.2.2]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hh.2.1 hh.2.1)
  · have j : cornerGap l h .yFace+cornerGap l h .xFace =
        (w+w)+(l.z+l.z) := by
      calc
        _ = (l.x+h.x)+(l.y+h.y)+(l.z+l.z) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.1,hx.2.1]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hl.2.2 hl.2.2)
  · exact False.elim (hne rfl)
  · have j : cornerGap l h .yFace+cornerGap l h .zFace =
        (w+w)+(l.x+l.x) := by
      calc
        _ = (l.y+h.y)+(l.z+h.z)+(l.x+l.x) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.2.1,hx.2.2]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hl.1 hl.1)
  · have j : cornerGap l h .zFace+cornerGap l h .perimeter =
        (w+w)+(h.z+h.z) := by
      calc
        _ = (l.x+h.x)+(l.y+h.y)+(h.z+h.z) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.1,hx.2.1]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hh.2.2 hh.2.2)
  · have j : cornerGap l h .zFace+cornerGap l h .xFace =
        (w+w)+(l.y+l.y) := by
      calc
        _ = (l.x+h.x)+(l.z+h.z)+(l.y+l.y) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.1,hx.2.2]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hl.2.1 hl.2.1)
  · have j : cornerGap l h .zFace+cornerGap l h .yFace =
        (w+w)+(l.x+l.x) := by
      calc
        _ = (l.y+h.y)+(l.z+h.z)+(l.x+l.x) := by
          simp only [cornerGap]
          ac_rfl
        _ = _ := by rw [hx.2.1,hx.2.2]
    rw [j]
    exact le_add_right_nonneg _ (add_nonneg hl.1 hl.1)
  · exact False.elim (hne rfl)

/-- If the simplex corner depth is at most the side length, distinct
    open corner regions cannot intersect. -/
theorem corner_regions_disjoint (w δ : R) (l h : Triple R)
    (hl : nonnegWidths l) (hh : nonnegWidths h) (hp : Complementary w l h)
    (C D : Corner) (hne : C≠D) (hδ : δ≤w) :
    ¬ (cornerGap l h C<δ ∧ cornerGap l h D<δ) := by
  intro bad
  have ha := (Laws.lt_iff.mp bad.1).1
  obtain ⟨hb,hne'⟩ := Laws.lt_iff.mp bad.2
  have j := corner_pair_gap w l h hl hh hp C D hne
  have hk : δ+δ≤cornerGap l h D+δ := by
    calc
      δ+δ≤w+w := add_le_add hδ hδ
      _≤cornerGap l h C+cornerGap l h D := j
      _≤δ+cornerGap l h D := Laws.leAdd _ ha
      _=cornerGap l h D+δ := Laws.addComm _ _
  exact hne' (Laws.leAnti hb (Laws.leAddCancel δ hk))

theorem gap_comparison (x g s δ : R) (h : x+g=s+δ) :
    g<δ ↔ s<x := by
  have f : g≤δ → s≤x := by
    intro hgd
    apply Laws.leAddCancel δ
    rw [← h]
    exact add_le_add_left x hgd
  have g' : s≤x → g≤δ := by
    intro hgd
    apply Laws.leAddCancel x
    have j := Laws.leAdd δ hgd
    rw [← h] at j
    simpa only [Laws.addComm g x,Laws.addComm δ x] using j
  constructor
  · intro j
    obtain ⟨hj,hn⟩ := Laws.lt_iff.mp j
    refine Laws.lt_iff.mpr ⟨f hj,?_⟩
    intro he
    have eq : x+g=x+δ := by simpa only [he] using h
    have hg : x+δ≤x+g := by rw [eq]; exact Laws.leRefl _
    have hgc : δ+x≤g+x := by
      calc
        δ+x = x+δ := Laws.addComm _ _
        _ ≤ x+g := hg
        _ = g+x := Laws.addComm _ _
    exact hn (Laws.leAnti hj (Laws.leAddCancel x hgc))
  · intro j
    obtain ⟨hj,hn⟩ := Laws.lt_iff.mp j
    refine Laws.lt_iff.mpr ⟨g' hj,?_⟩
    intro he
    rw [he] at h
    have j' : x≤s := Laws.leAddCancel δ (by rw [h]; exact Laws.leRefl _)
    exact hn (Laws.leAnti hj j')

def FacetViolation (P : R) (x : Triple R) : Corner → Prop
  | .perimeter => P<total x
  | .xFace => x.y+x.z<x.x
  | .yFace => x.x+x.z<x.y
  | .zFace => x.x+x.y<x.z

/-- If the lower/upper endpoints are `a,b`, the maximum overshoot is
    `δ=b-2a=3b-P`. Exactly the four displayed open corner regions
    violate the corresponding four facets. -/
theorem corner_facet_violation (P a b δ : R) (x l h : Triple R)
    (lo : Widths ⟨a,a,a⟩ x l) (hi : Complementary b x h)
    (htri : a+a+δ=b) (hper : b+b+b=P+δ) (c : Corner) :
    cornerGap l h c<δ ↔ FacetViolation P x c := by
  cases c with
  | perimeter =>
    change total h<δ ↔ P<total x
    apply gap_comparison
    calc
      total x+total h=(x.x+h.x)+(x.y+h.y)+(x.z+h.z) := by unfold total; ac_rfl
      _=b+b+b := by rw [hi.1,hi.2.1,hi.2.2]
      _=P+δ := hper
  | xFace =>
    change h.x+l.y+l.z<δ ↔ x.y+x.z<x.x
    apply gap_comparison
    calc
      _=(x.x+h.x)+l.y+l.z := by ac_rfl
      _=b+l.y+l.z := by rw [hi.1]
      _=(a+l.y)+(a+l.z)+δ := by rw [← htri]; ac_rfl
      _=x.y+x.z+δ := by rw [lo.2.1,lo.2.2]
  | yFace =>
    change l.x+h.y+l.z<δ ↔ x.x+x.z<x.y
    apply gap_comparison
    calc
      _=(x.y+h.y)+l.x+l.z := by ac_rfl
      _=b+l.x+l.z := by rw [hi.2.1]
      _=(a+l.x)+(a+l.z)+δ := by rw [← htri]; ac_rfl
      _=x.x+x.z+δ := by rw [lo.1,lo.2.2]
  | zFace =>
    change l.x+l.y+h.z<δ ↔ x.x+x.y<x.z
    apply gap_comparison
    calc
      _=(x.z+h.z)+l.x+l.y := by ac_rfl
      _=b+l.x+l.y := by rw [hi.2.2]
      _=(a+l.x)+(a+l.y)+δ := by rw [← htri]; ac_rfl
      _=x.x+x.y+δ := by rw [lo.1,lo.2.1]

/-- At scale three the widening lowers 1 by `d) and raises 2 by
    `d`. Its common forbidden-corner depth is `3d`. -/
theorem centered_widening_depth (a b d : R) (ha : a+d=1) (hb : b=1+1+d) :
    a+a+(d+d+d)=b ∧ b+b+b=six+(d+d+d) := by
  constructor
  · calc
      a+a+(d+d+d)=(a+d)+(a+d)+d := by ac_rfl
      _=b := by rw [ha,hb]
  · rw [hb]
    unfold six three
    ac_rfl

/-- Attainment by the unit-width cube at the scale `P=6`. -/
theorem unit_cube_attains :
    (∀ x : Triple R, CoordLE ⟨1,1,1⟩ x → CoordLE x ⟨1+1,1+1,1+1⟩ →
      PerimeterTriangle six x) ∧ volumeProduct (⟨1,1,1⟩ : Triple R)=1 := by
  have h : (1:R) ≤ 1+1 := le_add_self 1 one_nonneg
  exact ⟨(box_iff_four_corners six (⟨1,1,1⟩ : Triple R) ⟨1+1,1+1,1+1⟩
      ⟨h,h,h⟩).2 one_two_corners,
    by simp only [volumeProduct,Laws.oneMul]⟩

/-! ## Algebra behind the lower-bound coefficient

The substitution `a=3p`, `q>0` yields the sharp cubic inequality
supporting the choice of widening parameter `t=p/q=1/3`.
-/

def tripleTerm (a q : R) : R := a*q*q+a*q*q+a*q*q

def coeffCap (a q : R) : R := cube q+cube q+cube a

theorem lower_gap_identity (a q d : R) (h : a+d=q) :
    tripleTerm a q+(d*d)*(a+q+q)=coeffCap a q := by
  rw [← h]
  simp only [tripleTerm,coeffCap,cube,Laws.mulAdd,add_mul]
  ac_rfl

theorem upper_gap_identity (a q d : R) (h : q+d=a) :
    tripleTerm a q+(d*d)*(a+q+q)=coeffCap a q := by
  rw [← h]
  simp only [tripleTerm,coeffCap,cube,Laws.mulAdd,add_mul]
  ac_rfl

theorem ordered_cubic_coefficient (a q : R) (ha : 0≤a) (hq : 0<q) :
    tripleTerm a q≤coeffCap a q ∧ (tripleTerm a q=coeffCap a q ↔ a=q) := by
  have hq₀ := (Laws.lt_iff.mp hq).1
  have hpos : 0<a+q+q := by
    have hl : q≤a+q+q := le_add_left_nonneg q (add_nonneg ha hq₀)
    refine Laws.lt_iff.mpr ⟨Laws.leTrans hq₀ hl, ?_⟩
    intro hn
    rw [← hn] at hl
    exact (Laws.lt_iff.mp hq).2 (Laws.leAnti hq₀ hl)
  have hc := (Laws.lt_iff.mp hpos).1
  have witness : ∃ d : R, 0≤d ∧
      (tripleTerm a q+(d*d)*(a+q+q)=coeffCap a q) ∧ (d=0 → a=q) := by
    rcases Laws.leTotal a q with h|h
    · obtain ⟨d,hd,e⟩ := Laws.addDiff h
      refine ⟨d,hd,lower_gap_identity a q d e.symm,?_⟩
      intro dz
      simpa only [dz,add_zero] using e.symm
    · obtain ⟨d,hd,e⟩ := Laws.addDiff h
      refine ⟨d,hd,upper_gap_identity a q d e.symm,?_⟩
      intro dz
      simpa only [dz,add_zero] using e
  obtain ⟨d,hd,e,hEq⟩ := witness
  refine ⟨?_,⟨?_,?_⟩⟩
  · rw [← e]
    exact le_add_right_nonneg _ (mul_nonneg (mul_nonneg hd hd) hc)
  · intro hm
    have hzero : (d*d)*(a+q+q)≤0 := by
      apply Laws.leAddCancel (tripleTerm a q)
      calc
        _ = tripleTerm a q+(d*d)*(a+q+q) := Laws.addComm _ _
        _ = coeffCap a q := e
        _ ≤ 0+tripleTerm a q := by rw [Laws.zeroAdd,hm]; exact Laws.leRefl _
    by_cases hz : d=0
    · exact hEq hz
    · have hp : 0<d := Laws.lt_iff.mpr ⟨hd,fun hh => hz hh.symm⟩
      have j := Laws.lt_iff.mp (Laws.mulPos (Laws.mulPos hp hp) hpos)
      exact False.elim (j.2 (Laws.leAnti j.1 hzero))
  · intro hh
    subst q
    unfold tripleTerm coeffCap cube
    rfl

/-- Clearing denominators, `t-3t^3≤2/9` for `t=p/q≥0`, with equality
    exactly at `3*p=q`. No optimization or asymptotic argument is used. -/
theorem best_widening_coefficient (p q : Int) (hp : 0≤p) (hq : 0<q) :
    9*p*q*q≤2*q*q*q+27*p*p*p ∧
    (9*p*q*q=2*q*q*q+27*p*p*p ↔ 3*p=q) := by
  have hp₃ : (0:Int)≤3*p := Int.mul_nonneg (by decide) hp
  have h := ordered_cubic_coefficient (3*p) q hp₃ hq
  have lh : tripleTerm (3*p) q=9*p*q*q := by
    simp only [tripleTerm,Int.mul_assoc]
    omega
  have s₁ : cube (3*p)=(3*3*3)*(p*p*p) := by unfold cube; ac_rfl
  have s₂ : (3*3*3:Int)=27 := by decide
  have rh : coeffCap (3*p) q=2*q*q*q+27*p*p*p := by
    unfold coeffCap
    rw [s₁,s₂]
    simp only [cube,Int.mul_assoc]
    omega
  rwa [lh,rh] at h

/-! ## Algebraic entropy-recurrence interface

No entropy, probability law, or conditional distribution is defined
here. Given the cubic drop from the mathematical proof, these lemmas
check the step and additive growth of the inverse-square sequence.
-/

/-- The recurrence step before taking reciprocals. -/
theorem inverse_square_cross (a b c : R) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : b+c*cube a≤a) :
    b*b+(c+c)*((a*a)*(b*b))≤a*a := by
  have hb' : b≤a := Laws.leTrans
    (le_add_right_nonneg _ (mul_nonneg hc (cube_nonneg ha))) h
  obtain ⟨d,hd,e⟩ := Laws.addDiff hb'
  have hcA : c*cube a≤d := by
    apply Laws.leAddCancel b
    simpa only [Laws.addComm (c*cube a) b, Laws.addComm d b,← e] using h
  have hSq : b*b+b*b≤a*(a+b) := by
    rw [Laws.mulAdd]
    exact add_le_add (mul_le_mul hb' hb' hb ha) (mul_le_mul hb' (Laws.leRefl b) hb ha)
  have hB := Laws.leMul (c*(a*a)) (mul_nonneg hc (mul_nonneg ha ha)) hSq
  have hD : (c+c)*((a*a)*(b*b))≤d*(a+b) := by
    calc
      _ = (c*(a*a))*(b*b+b*b) := by simp only [add_mul,Laws.mulAdd]; ac_rfl
      _ ≤ (c*(a*a))*(a*(a+b)) := hB
      _ = (c*cube a)*(a+b) := by unfold cube; ac_rfl
      _ ≤ d*(a+b) := mul_le_mul hcA (Laws.leRefl _) (add_nonneg ha hb) hd
  calc
    b*b+(c+c)*((a*a)*(b*b))≤b*b+d*(a+b) := add_le_add_left _ hD
    _=a*a := by rw [e]; simp only [Laws.mulAdd,add_mul]; ac_rfl

theorem reciprocal_square_step (a b c ia ib : R) (ha : 0≤a)
    (hb : 0≤b) (hc : 0≤c) (hia : 0≤ia) (hib : 0≤ib)
    (eA : (a*a)*ia=1) (eB : (b*b)*ib=1) (h : b+c*cube a≤a) :
    ia+(c+c)≤ib := by
  have hm := Laws.leMul (ia*ib) (mul_nonneg hia hib) (inverse_square_cross a b c ha hb hc h)
  have j₁ : (ia*ib)*(b*b) = ((b*b)*ib)*ia := by ac_rfl
  have j₂ : (ia*ib)*((c+c)*((a*a)*(b*b))) =
      (((a*a)*ia)*((b*b)*ib))*(c+c) := by ac_rfl
  have j₃ : (ia*ib)*(a*a)=((a*a)*ia)*ib := by ac_rfl
  rw [Laws.mulAdd,j₁,j₂,j₃,eA,eB,Laws.oneMul,Laws.oneMul,Laws.oneMul,Laws.oneMul] at hm
  exact hm

def copies (a : R) : Nat→R
  | 0 => 0
  | n+1 => copies a n+a

theorem growth_telescope (v : Nat→R) (d : R) (m : Nat)
    (h : ∀ j<m, v j+d≤v (j+1)) :
    v 0+copies d m≤v m := by
  induction m with
  | zero =>
    simp only [copies,add_zero]
    exact Laws.leRefl _
  | succ m ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := Laws.leAdd d h₁
    have h₃ := h m (by omega)
    rw [Laws.addAssoc] at h₂
    exact Laws.leTrans h₂ h₃

theorem recurrence_certificate (a invSq : Nat→R) (c : R) (m : Nat)
    (hc : 0≤c) (ha : ∀ j≤m, 0≤a j) (hi : ∀ j≤m, 0≤invSq j)
    (he : ∀ j≤m, (a j*a j)*invSq j=1)
    (h : ∀ j<m, a (j+1)+c*cube (a j)≤a j) :
    invSq 0+copies (c+c) m≤invSq m := by
  apply growth_telescope
  intro j hj
  exact reciprocal_square_step (a j) (a (j+1)) c (invSq j) (invSq (j+1))
    (ha j (by omega)) (ha (j+1) (by omega)) hc
    (hi j (by omega)) (hi (j+1) (by omega))
    (he j (by omega)) (he (j+1) (by omega)) (h j hj)

/-! ## Kernel dependency audit -/
#print axioms box_iff_four_corners
#print axioms double_width_sum
#print axioms center_slack
#print axioms three_amgm
#print axioms max_box_volume
#print axioms unique_max_box
#print axioms unit_cube_attains
#print axioms point_list_count
#print axioms point_palette_bound
#print axioms cell_palette_bound
#print axioms corner_facet_violation
#print axioms centered_widening_depth
#print axioms corner_pair_gap
#print axioms corner_regions_disjoint
#print axioms best_widening_coefficient
#print axioms inverse_square_cross
#print axioms reciprocal_square_step
#print axioms recurrence_certificate

end PerimeterMetric
