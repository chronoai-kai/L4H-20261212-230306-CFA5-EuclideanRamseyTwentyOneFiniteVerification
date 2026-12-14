import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 310390080 (.node 155195040 (.node 123243120 (.leaf 99768240) .empty) (.leaf 232792560)) (.node 698377680 (.leaf 465585120) (.leaf 910007280))) (.node 1396755360 (.node 1047566520 (.leaf 957036080) (.leaf 1163962800)) (.node 1629547920 (.leaf 1417918320) (.leaf 1671873840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2405523120 (.node 2017535520 (.node 1925829360 (.leaf 1914072160) (.leaf 1997115120)) (.node 2128389120 (.leaf 2095133040) (.leaf 2228157360))) (.node 2664181520 (.node 2560718160 (.leaf 2413691280) (.leaf 2660486400)) (.node 3092815440 (.leaf 2871108240) (.leaf 3163240080))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4203959760 (.node 3724680960 (.node 3569485920 (.node 3491888400 (.leaf 3259095840) .empty) (.leaf 3621217600)) (.node 4112668560 (.leaf 3957473520) (.leaf 4157010000))) (.node 5221204560 (.node 4578253680 (.leaf 4371326960) (.leaf 5121436320)) (.node 5328363040 (.leaf 5276631360) (.leaf 5354228880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6285399120 (.node 6078472400 (.node 5819814000 (.leaf 5587021440) (.leaf 6052606560)) (.node 6185630880 (.leaf 6169002840) (.leaf 6203237040))) (.node 6793310160 (.node 6717728160 (.leaf 6539354640) (.leaf 6750984240)) (.node 6983776800 (.leaf 6828581760) (.leaf 7047265680))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5431826400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3192583680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7914947040 (.node 7555176720 (.node 7301221200 (.node 7249825440 (.leaf 7243956720) .empty) (.leaf 7526959440)) (.node 7785617840 (.leaf 7781922720) (.leaf 7798550760))) (.node 8368279920 (.node 8147739600 (.leaf 7992544560) (.leaf 8214251760)) (.node 8535727200 (.leaf 8380532160) (.leaf 8613324720))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9492763280 (.node 8846117280 (.node 8768519760 (.leaf 8690922240) (.leaf 8784856080)) (.node 9234104880 (.leaf 9078909840) (.leaf 9278446320))) (.node 10242872640 (.node 9699690000 (.leaf 9544494960) (.leaf 10010080080)) (.node 10342640880 (.leaf 10283953680) (.leaf 10346336000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8639190560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11839164480 (.node 11199908720 (.node 10774969920 (.node 10708457760 (.leaf 10475665200) .empty) (.leaf 10941250320)) (.node 11324673360 (.leaf 11307067200) (.leaf 11406835440))) (.node 12053481440 (.node 11914746480 (.leaf 11872420560) (.leaf 11950018080)) (.node 12168702000 (.leaf 12105213120) (.leaf 12182810640))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13269175920 (.node 12907054160 (.node 12570798240 (.leaf 12422657520) (.leaf 12676613040)) (.node 12930568560 (.leaf 12919987080) (.leaf 13036383360))) (.node 13657163520 (.node 13335688080 (.leaf 13323950640) (.leaf 13501968480)) (.node 13812358560 (.leaf 13734761040) (.leaf 13889956080))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12271493520 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10398067680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7138971840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15156020880 (.node 14665931280 (.node 14549535000 (.node 14407272880 (.leaf 14399882640) .empty) (.leaf 14614199600)) (.node 14832211680 (.leaf 14739444720) (.leaf 15131516400))) (.node 15896406240 (.node 15597101520 (.leaf 15364308960) (.leaf 15829894080)) (.node 16114418320 (.leaf 16062686640) (.leaf 16179082920))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17392929840 (.node 16993856880 (.node 16428503520 (.leaf 16328735280) (.leaf 16838661840)) (.node 17226649440 (.leaf 17071454400) (.leaf 17304246960))) (.node 17692234560 (.node 17459442000 (.leaf 17404667280) (.leaf 17544093840)) (.node 17821563760 (.leaf 17798049360) (.leaf 18028490480))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16321345040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18778599840 (.node 18457124400 (.node 18390612240 (.node 18305960400 (.leaf 18157819680) .empty) (.leaf 18445386960)) (.node 18559915920 (.leaf 18545807280) (.leaf 18623404800))) (.node 19521318960 (.node 19088989920 (.leaf 18856197360) (.leaf 19421550720)) (.node 19735635920 (.leaf 19528709200) (.leaf 19787367600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21110609520 (.node 20385977040 (.node 20252952720 (.leaf 20020160160) (.leaf 20330550240)) (.node 20485745280 (.leaf 20444664240) (.leaf 20718537840))) (.node 21450171600 (.node 21235854640 (.leaf 21184122960) (.leaf 21300519240)) (.node 21527185680 (.leaf 21485383920) (.leaf 21882500640))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19953648000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18052004880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22813670880 (.node 22348085760 (.node 22115293200 (.node 22089427360 (.leaf 22037695680) .empty) (.leaf 22192890720)) (.node 22580878320 (.leaf 22514366160) (.leaf 22736073360))) (.node 23173441200 (.node 22930067160 (.leaf 22919485680) (.leaf 22943000080)) (.node 23478792480 (.leaf 23427396720) (.leaf 23578560720))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24443218800 (.node 23900036160 (.node 23744841120 (.leaf 23681352240) (.leaf 23796572800)) (.node 23977633680 (.leaf 23935307760) (.leaf 24010889760))) (.node 24676011360 (.node 24542987040 (.leaf 24525380880) (.leaf 24650145520)) (.node 25075084320 (.leaf 24908803920) (.leaf 25141596480))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23667243600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 26150364240 (.node 25507413360 (.node 25451986560 (.leaf 25374389040) (.leaf 25503718240)) (.node 25607181600 (.leaf 25566100560) (.leaf 25839974160))) (.node 26771144400 (.node 26571607920 (.leaf 26357290960) (.leaf 26615949360)) (.node 27159132000 (.leaf 27003936960) (.leaf 27236729520))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 27935107200 (.node 27635802480 (.node 27481774320 (.leaf 27469522080) (.leaf 27565377840)) (.node 27857509680 (.leaf 27702314640) (.leaf 27898350480))) (.node 28167899760 (.node 28064436400 (.leaf 28051503480) (.leaf 28068131520)) (.node 28548833040 (.leaf 28323094800) (.leaf 28600228800))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27314327040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25296791520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21960098160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14364670320 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 29310699600 (.node 29021472480 (.node 28814545760 (.node 28802788560 (.leaf 28711082400) .empty) (.leaf 28866277440)) (.node 29099070000 (.leaf 29056744080) (.leaf 29132326080))) (.node 29797447680 (.node 29681051400 (.leaf 29564655120) (.leaf 29771581840)) (.node 30263032800 (.leaf 30030240240) (.leaf 30418227840))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 31478727280 (.node 30728617920 (.node 30573422880 (.leaf 30521691200) (.leaf 30628849680)) (.node 31271800560 (.leaf 31194203040) (.leaf 31310599320))) (.node 31892580720 (.node 31693044240 (.leaf 31646094480) (.leaf 31737385680)) (.node 32228836640 (.leaf 32125373280) (.leaf 32280568320))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 30495825360 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 33621896880 (.node 33185872720 (.node 32686814160 (.node 32657470560 (.leaf 32590958400) .empty) (.leaf 32978946000)) (.node 33289336080 (.leaf 33189567840) (.leaf 33444531120))) (.node 33852939120 (.node 33754921200 (.leaf 33721665120) (.leaf 33832518720)) (.node 33987713760 (.leaf 33924224880) (.leaf 34178180400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 35384469120 (.node 34686091440 (.node 34432135920 (.leaf 34269515280) (.leaf 34453298880)) (.node 34940046960 (.leaf 34918884000) (.leaf 35151676560))) (.node 35750286000 (.node 35617261680 (.leaf 35539664160) (.leaf 35726811120)) (.node 36393236880 (.leaf 36082846800) (.leaf 36432035640))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 34220506320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 32358165840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 75411095760 (.node 74726411760 (.node 37014017040 (.node 36814480560 (.leaf 36781224480) .empty) (.leaf 37246809600)) (.node 75075600600 (.leaf 75036801840) (.leaf 75358277280))) (.node 76355959680 (.node 75657582000 (.leaf 75458045520) (.leaf 75890374560)) (.node 76705148520 (.leaf 76422471840) (.leaf 76743947280))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 77985507600 (.node 77519922480 (.node 77386898160 (.leaf 77054337360) (.leaf 77410373040)) (.node 77752715040 (.leaf 77597520000) (.leaf 77943181680))) (.node 78683885280 (.node 78218300160 (.leaf 78197137200) (.leaf 78451092720)) (.node 78867668880 (.leaf 78705048240) (.leaf 78916677840))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 76954569120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 80158238160 (.node 79515287280 (.node 79304665440 (.leaf 79149470400) (.leaf 79382262960)) (.node 79847848080 (.leaf 79615055520) (.leaf 79947616320))) (.node 81011810880 (.node 80546225760 (.leaf 80479713600) (.leaf 80856615840)) (.node 81399798480 (.leaf 81244603440) (.leaf 81444139920))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 82615492960 (.node 82408566240 (.node 81826584840 (.leaf 81658456880) (.leaf 81865383600)) (.node 82531809360 (.leaf 82508334480) (.leaf 82563761280))) (.node 83106943920 (.node 82718956320 (.leaf 82641358800) (.leaf 82874151360)) (.node 83365602320 (.leaf 83339736480) (.leaf 83456132760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 81491089680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 78959003760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 36714712320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 84531086640 (.node 84270906720 (.node 84038114160 (.node 84004858080 (.leaf 83826484560) .empty) (.leaf 84080440080)) (.node 84334395600 (.leaf 84322638400) (.leaf 84426101760))) (.node 84822257520 (.node 84588351120 (.leaf 84536955360) (.leaf 84814089360)) (.node 85069052640 (.leaf 84969284400) (.leaf 85072747760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 85900454640 (.node 85571806320 (.node 85279674480 (.leaf 85238833680) (.leaf 85501381680)) (.node 85667662080 (.leaf 85601149920) (.leaf 85822857120))) (.node 86366039760 (.node 86029783840 (.leaf 85978052160) (.leaf 86133247200)) (.node 86565576240 (.leaf 86521234800) (.leaf 86779893200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 85202076960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 88487038640 (.node 87840392640 (.node 87685197600 (.node 87629770800 (.leaf 87530002560) .empty) (.leaf 87762795120)) (.node 88228380240 (.leaf 87995587680) (.leaf 88461172800))) (.node 88693965360 (.node 88594197120 (.leaf 88577569080) (.leaf 88611803280)) (.node 89126294400 (.leaf 88947920880) (.leaf 89159550480))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 89652522960 (.node 89455831920 (.node 89340611360 (.leaf 89237148000) (.leaf 89392343040)) (.node 89547538080 (.leaf 89469940560) (.leaf 89558623440))) (.node 89963742960 (.node 89709787440 (.leaf 89658391680) (.leaf 89935525680)) (.node 90207117000 (.leaf 90194184080) (.leaf 90323513280))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 89201876400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 86986819920 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 91193422320 (.node 91021890960 (.node 90789098400 (.node 90622818000 (.leaf 90556305840) .empty) (.leaf 90944293440)) (.node 91099488480 (.leaf 91047756800) (.leaf 91177086000))) (.node 91687012560 (.node 91609998480 (.leaf 91254683520) (.leaf 91651800240)) (.node 91836664920 (.leaf 91720268640) (.leaf 91901329520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 92884231440 (.node 92692519920 (.node 92418646320 (.leaf 92108256240) (.leaf 92651438880)) (.node 92754902240 (.leaf 92751207120) (.leaf 92806633920))) (.node 93608474960 (.node 93183536160 (.leaf 93117024000) (.leaf 93349816560)) (.node 93815401680 (.leaf 93715633440) (.leaf 94247730720))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 91953061200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 95085179280 (.node 94591376880 (.node 94513779360 (.leaf 94358584320) (.leaf 94577268240)) (.node 94831223760 (.leaf 94680059760) (.leaf 94979364480))) (.node 95444949600 (.node 95315620400 (.leaf 95108693680) (.leaf 95339134800)) (.node 95677742160 (.leaf 95593090320) (.leaf 95732516880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 96958101240 (.node 96298522320 (.node 96065729760 (.leaf 95910534720) (.leaf 96143327280)) (.node 96808448880 (.leaf 96773236560) (.leaf 96815839120))) (.node 97307290080 (.node 97074497520 (.leaf 97022765840) (.leaf 97240777920)) (.node 97564587120 (.leaf 97540082640) (.leaf 97772875200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 95744254320 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 94280986800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90401110800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 83572529040 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28606097520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 52 83 27314327040) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (83 * (maximumGapScale / 10) : ℕ) 3569485920 =
      [0, 9311702400, 36626029440, 36626029440, 39729930240, 43842598800, 44773769040, 57499762320, 66423477120, 68285817600, 77675117520, 77985507600, 80080640640, 80701420800, 90013123200, 91254683520, 97540082640, 98160862800, 99092033040, 104368664400, 117715437840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 83 3569485920 = 27314327040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 52 83 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 52 83 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 52 83 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 52 83 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 52 83 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 52 83 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 52 83 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 52 83 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 52 83 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 52 83 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 52 83 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 52 83 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 52 83 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 52 83 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 52 83 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 52 83 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 52 83 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 52 83 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 52 83 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 52 83 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 52 83 20 phases = true := by
  decide +kernel

theorem exactSample_52_83 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((83 : ℕ) : ℝ)/10) =
      ((27314327040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 52 83 (by decide) 27314327040 3569485920 phases ?_ phasesBound witnessGap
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
