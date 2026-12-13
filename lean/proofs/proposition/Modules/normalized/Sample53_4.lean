import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 104756652000 =
      [0, 0, 17692234560, 17692234560, 33522128640, 33522128640, 47489682240, 47489682240, 59594895360, 59594895360, 69837768000, 69837768000, 78218300160, 78218300160, 84736491840, 84736491840, 89392343040, 89392343040, 92185853760, 92185853760, 93117024000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 4 104756652000 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 4 0 30263032800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 4 1 30263032800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 4 2 30263032800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 4 3 30263032800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 4 4 30263032800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 4 5 30263032800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 4 6 30263032800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 4 7 30263032800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 4 8 30263032800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 4 9 30263032800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 4 10 30263032800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 4 11 30263032800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 4 12 30263032800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 4 13 30263032800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 4 14 30263032800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 4 15 30263032800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 4 16 30263032800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 4 17 30263032800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 4 18 30263032800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 4 19 30263032800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 4 20 30263032800 = true := by
  decide +kernel

theorem exactSample_53_4 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 4 (by decide) 30263032800 104756652000 ?_ witnessGap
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
