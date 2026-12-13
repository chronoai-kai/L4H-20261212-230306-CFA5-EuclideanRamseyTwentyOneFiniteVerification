import NatCertificate

private theorem witnessPoints :
    intSortedPoints (22 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 8846117280 =
      [0, 4655851200, 4655851200, 6285399120, 6285399120, 17459442000, 17459442000, 18390612240, 23046463440, 23046463440, 24210426240, 24210426240, 30728617920, 38177979840, 38177979840, 40738698000, 40738698000, 41669868240, 46558512000, 46558512000, 49352022720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 22 3 8846117280 = 11174042880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 22 3 0 11174042880 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 22 3 1 11174042880 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 22 3 2 11174042880 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 22 3 3 11174042880 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 22 3 4 11174042880 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 22 3 5 11174042880 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 22 3 6 11174042880 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 22 3 7 11174042880 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 22 3 8 11174042880 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 22 3 9 11174042880 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 22 3 10 11174042880 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 22 3 11 11174042880 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 22 3 12 11174042880 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 22 3 13 11174042880 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 22 3 14 11174042880 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 22 3 15 11174042880 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 22 3 16 11174042880 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 22 3 17 11174042880 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 22 3 18 11174042880 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 22 3 19 11174042880 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 22 3 20 11174042880 = true := by
  decide +kernel

theorem exactSample_22_3 :
    ramseyMaxGap ((22 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((11174042880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 22 3 (by decide) 11174042880 8846117280 ?_ witnessGap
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
