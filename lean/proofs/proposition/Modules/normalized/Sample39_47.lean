import NatCertificate

private theorem witnessPoints :
    intSortedPoints (39 * maximumGapScale : ℕ) 21
      (47 * (maximumGapScale / 10) : ℕ) 53542288800 =
      [0, 0, 3491888400, 3491888400, 4655851200, 11174042880, 11174042880, 13269175920, 13269175920, 26305559280, 26305559280, 30728617920, 30728617920, 51679948320, 51679948320, 64716331680, 64716331680, 84503699280, 84503699280, 87762795120, 87762795120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 39 47 53542288800 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 39 47 0 20951330400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 39 47 1 20951330400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 39 47 2 20951330400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 39 47 3 20951330400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 39 47 4 20951330400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 39 47 5 20951330400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 39 47 6 20951330400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 39 47 7 20951330400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 39 47 8 20951330400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 39 47 9 20951330400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 39 47 10 20951330400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 39 47 11 20951330400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 39 47 12 20951330400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 39 47 13 20951330400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 39 47 14 20951330400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 39 47 15 20951330400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 39 47 16 20951330400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 39 47 17 20951330400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 39 47 18 20951330400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 39 47 19 20951330400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 39 47 20 20951330400 = true := by
  decide +kernel

theorem exactSample_39_47 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((47 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 39 47 (by decide) 20951330400 53542288800 ?_ witnessGap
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
