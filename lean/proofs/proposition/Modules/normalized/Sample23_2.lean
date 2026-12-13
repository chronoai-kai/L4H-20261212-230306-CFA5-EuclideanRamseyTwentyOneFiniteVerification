import NatCertificate

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 13734761040 =
      [0, 6750984240, 6750984240, 7914947040, 8147739600, 10475665200, 10475665200, 20951330400, 20951330400, 24210426240, 26771144400, 30263032800, 30263032800, 35850054240, 35850054240, 37712394720, 39341942640, 41669868240, 44696171520, 52843911120, 52843911120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 2 13734761040 = 10475665200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 23 2 0 10475665200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 23 2 1 10475665200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 23 2 2 10475665200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 23 2 3 10475665200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 23 2 4 10475665200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 23 2 5 10475665200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 23 2 6 10475665200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 23 2 7 10475665200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 23 2 8 10475665200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 23 2 9 10475665200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 23 2 10 10475665200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 23 2 11 10475665200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 23 2 12 10475665200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 23 2 13 10475665200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 23 2 14 10475665200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 23 2 15 10475665200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 23 2 16 10475665200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 23 2 17 10475665200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 23 2 18 10475665200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 23 2 19 10475665200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 23 2 20 10475665200 = true := by
  decide +kernel

theorem exactSample_23_2 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((10475665200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 23 2 (by decide) 10475665200 13734761040 ?_ witnessGap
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
