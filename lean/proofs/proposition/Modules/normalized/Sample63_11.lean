import NatCertificate

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 87297210000 =
      [0, 931170240, 8380532160, 16295479200, 17692234560, 20951330400, 33522128640, 35850054240, 44230586400, 45627341760, 49817607840, 49817607840, 50283192960, 56801384640, 56801384640, 86133247200, 92185853760, 108481332960, 117327450240, 122448886560, 143400216960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 11 87297210000 = 29331862560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 63 11 0 29331862560 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 63 11 1 29331862560 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 63 11 2 29331862560 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 63 11 3 29331862560 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 63 11 4 29331862560 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 63 11 5 29331862560 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 63 11 6 29331862560 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 63 11 7 29331862560 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 63 11 8 29331862560 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 63 11 9 29331862560 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 63 11 10 29331862560 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 63 11 11 29331862560 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 63 11 12 29331862560 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 63 11 13 29331862560 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 63 11 14 29331862560 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 63 11 15 29331862560 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 63 11 16 29331862560 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 63 11 17 29331862560 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 63 11 18 29331862560 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 63 11 19 29331862560 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 63 11 20 29331862560 = true := by
  decide +kernel

theorem exactSample_63_11 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29331862560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 63 11 (by decide) 29331862560 87297210000 ?_ witnessGap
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
