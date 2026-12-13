import TableIntervals

def accepted19 : List (ℕ × ℤ) :=
  []

def rejected19_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,39574735200),
  (2,12803590800),
  (3,8147739600),
  (4,12687194520),
  (5,1163962800),
  (6,35617261680),
  (7,10010080080),
  (8,18080222160),
  (9,16655249520),
  (10,16036820800),
  (11,698377680),
  (12,32590958400),
  (13,19250154000),
  (14,1163962800),
  (15,18623404800),
  (16,36082846800),
  (17,29480003280),
  (18,4655851200),
  (19,4423058640)]

def rejected19_1 : List (ℕ × ℤ) :=
  [(20,2618916300),
  (21,465585120),
  (22,532097280),
  (23,25607181600),
  (24,10010080080),
  (25,1163962800),
  (26,29628144000),
  (27,465585120),
  (28,8247507840),
  (29,6158421360),
  (30,0),
  (31,25374389040),
  (32,5819814000),
  (33,15597101520),
  (34,2793510720),
  (35,3200897700),
  (36,31426995600),
  (37,13269175920),
  (38,0),
  (39,2172730560)]

def rejected19_2 : List (ℕ × ℤ) :=
  [(40,31194203040),
  (41,2095133040),
  (42,931170240),
  (43,14877560880),
  (44,2793510720),
  (45,9311702400),
  (46,6983776800),
  (47,24443218800),
  (48,41902660800),
  (49,15131516400),
  (50,8147739600),
  (51,16062686640),
  (52,7237732320),
  (53,1629547920),
  (54,931170240),
  (55,27702314640),
  (56,1784742960),
  (57,4423058640),
  (58,8846117280),
  (59,34918884000)]

def rejected19_3 : List (ℕ × ℤ) :=
  [(60,18914395500),
  (61,3491888400),
  (62,6518191680),
  (63,1396755360),
  (64,26538351840),
  (65,1163962800),
  (66,15956871840),
  (67,831402000),
  (68,2560718160),
  (69,28464181200),
  (70,0),
  (71,12105213120),
  (72,40738698000),
  (73,6351911280),
  (74,6750984240),
  (75,15422507100),
  (76,0),
  (77,698377680),
  (78,32971891680),
  (79,30263032800)]

def rejected19_4 : List (ℕ × ℤ) :=
  [(80,3491888400),
  (81,7914947040),
  (82,2865139200),
  (83,33754921200),
  (84,2793510720),
  (85,6078472400),
  (86,5460043680),
  (87,310390080),
  (88,8846117280),
  (89,25141596480),
  (90,0),
  (91,5703417720),
  (92,13967553600),
  (93,9311702400),
  (94,26771144400)]

def rejected19 : List (ℕ × ℤ) := rejected19_0 ++ rejected19_1 ++ rejected19_2 ++ rejected19_3 ++ rejected19_4

theorem checked_keys_19 : (accepted19.map Prod.fst).toFinset ∪
    (rejected19.map Prod.fst).toFinset = Finset.range (5*19) := by
  decide +kernel

theorem period_card_19 : (tablePeriodIntervals 19 accepted19).card = 0 := by
  decide +kernel

theorem admissible_19 : ∀ entry ∈ accepted19, tableEntryAdmissible 19 entry := by
  simp [accepted19]

private theorem rejection_0 : rejectionChecks 19 rejected19_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 19 rejected19_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 19 rejected19_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 19 rejected19_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 19 rejected19_4 = true := by
  decide +kernel

theorem checked_rejections_19 : ∀ entry ∈ rejected19,
    (((19-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((19 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 19 (by decide)
  simp only [rejected19, rejectionChecks_append,
    show (rejectionChecks 19 rejected19_0) = true from rejection_0, show (rejectionChecks 19 rejected19_1) = true from rejection_1, show (rejectionChecks 19 rejected19_2) = true from rejection_2, show (rejectionChecks 19 rejected19_3) = true from rejection_3, show (rejectionChecks 19 rejected19_4) = true from rejection_4, Bool.and_true]
