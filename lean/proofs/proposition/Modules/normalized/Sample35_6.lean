import NatCertificate

private theorem witnessPoints :
    intSortedPoints (35 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 37557199680 =
      [0, 0, 775975200, 4345461120, 9001312320, 12105213120, 15209113920, 17071454400, 17537039520, 18623404800, 19244184960, 21727305600, 37712394720, 37712394720, 42523440960, 50283192960, 55094239200, 69682572960, 71855303520, 75269594400, 76045569600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 35 6 37557199680 = 15985089120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 35 6 0 15985089120 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 35 6 1 15985089120 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 35 6 2 15985089120 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 35 6 3 15985089120 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 35 6 4 15985089120 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 35 6 5 15985089120 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 35 6 6 15985089120 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 35 6 7 15985089120 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 35 6 8 15985089120 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 35 6 9 15985089120 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 35 6 10 15985089120 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 35 6 11 15985089120 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 35 6 12 15985089120 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 35 6 13 15985089120 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 35 6 14 15985089120 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 35 6 15 15985089120 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 35 6 16 15985089120 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 35 6 17 15985089120 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 35 6 18 15985089120 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 35 6 19 15985089120 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 35 6 20 15985089120 = true := by
  decide +kernel

theorem exactSample_35_6 :
    ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((15985089120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 35 6 (by decide) 15985089120 37557199680 ?_ witnessGap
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
