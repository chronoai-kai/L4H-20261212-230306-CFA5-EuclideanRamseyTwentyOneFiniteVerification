import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (125 * (maximumGapScale / 10) : ℕ) 15131516400 =
      [0, 0, 4655851200, 4655851200, 30263032800, 30263032800, 41902660800, 41902660800, 48886437600, 48886437600, 62853991200, 62853991200, 97772875200, 97772875200, 118724205600, 118724205600, 128035908000, 137347610400, 137347610400, 139675536000, 139675536000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 125 15131516400 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 125 0 34918884000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 125 1 34918884000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 125 2 34918884000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 125 3 34918884000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 125 4 34918884000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 125 5 34918884000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 125 6 34918884000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 125 7 34918884000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 125 8 34918884000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 125 9 34918884000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 125 10 34918884000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 125 11 34918884000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 125 12 34918884000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 125 13 34918884000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 125 14 34918884000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 125 15 34918884000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 125 16 34918884000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 125 17 34918884000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 125 18 34918884000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 125 19 34918884000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 125 20 34918884000 = true := by
  decide +kernel

theorem exactSample_61_125 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((125 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 125 (by decide) 34918884000 15131516400 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
