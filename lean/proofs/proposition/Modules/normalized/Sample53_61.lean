import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (61 * (maximumGapScale / 10) : ℕ) 74859436080 =
      [0, 332560800, 10974506400, 13967553600, 17758746720, 17958283200, 26671376160, 26737888320, 34320274560, 40239856800, 49285510560, 52212045600, 52212045600, 81610420320, 90257001120, 96243095520, 97240777920, 102096165600, 102162677760, 113868817920, 116861865120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 61 74859436080 = 29398374720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 61 0 29398374720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 61 1 29398374720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 61 2 29398374720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 61 3 29398374720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 61 4 29398374720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 61 5 29398374720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 61 6 29398374720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 61 7 29398374720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 61 8 29398374720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 61 9 29398374720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 61 10 29398374720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 61 11 29398374720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 61 12 29398374720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 61 13 29398374720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 61 14 29398374720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 61 15 29398374720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 61 16 29398374720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 61 17 29398374720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 61 18 29398374720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 61 19 29398374720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 61 20 29398374720 = true := by
  decide +kernel

theorem exactSample_53_61 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((61 : ℕ) : ℝ)/10) =
      ((29398374720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 61 (by decide) 29398374720 74859436080 ?_ witnessGap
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
