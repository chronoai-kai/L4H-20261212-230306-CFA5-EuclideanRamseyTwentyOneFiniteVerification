import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 358142400 (.node 116396280 (.node 87297210 (.node 58198140 (.leaf 0) .empty) (.leaf 109549440)) (.node 301260960 (.leaf 296281440) (.leaf 332560800))) (.node 775975200 (.node 492972480 (.node 465585120 (.leaf 426786360) .empty) (.leaf 731633760)) (.node 957036080 (.leaf 853572720) (.leaf 1130706720))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1629547920 (.node 1269777600 (.node 1222160940 (.node 1193061870 (.leaf 1163962800) .empty) (.leaf 1241560320)) (.node 1529779680 (.leaf 1396755360) (.leaf 1590749160))) (.node 1862340480 (.node 1650710880 (.leaf 1641800160) (.leaf 1707145440)) (.node 1933968960 (.leaf 1928852640) (.leaf 2095133040))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1146055680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5017972960 (.node 4740503040 (.node 4722363360 (.node 2327925600 (.leaf 2276193920) .empty) (.leaf 4738013280)) (.node 4914509600 (.leaf 4811046240) (.leaf 4966241280))) (.node 5439994560 (.node 5088180240 (.leaf 5085622080) (.leaf 5121436320)) (.node 5703417720 (.leaf 5587021440) (.leaf 5886326160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6518191680 (.node 6130204080 (.node 6052606560 (.node 5936210280 (.leaf 5919582240) .empty) (.leaf 6094932480)) (.node 6440594160 (.leaf 6337130800) (.leaf 6475865760))) (.node 6809182380 (.node 6697262880 (.leaf 6684472080) (.leaf 6717728160)) (.node 6838281450 (.leaf 6812245440) (.leaf 6856799040))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5909349600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2172730560 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7708020320 (.node 7515874080 (.node 7482618000 (.node 7449361920 (.leaf 6983776800) .empty) (.leaf 7485176160)) (.node 7604556960 (.leaf 7552825280) (.leaf 7656288640))) (.node 7914947040 (.node 7830295200 (.leaf 7759752000) (.leaf 7863215360)) (.node 8211228480 (.leaf 7973145180) (.leaf 8225337120))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8768519760 (.node 8407919520 (.node 8341733400 (.node 8280763920 (.leaf 8273089440) .empty) (.leaf 8380532160)) (.node 8613324720 (.leaf 8599631040) (.leaf 8690922240))) (.node 8983054080 (.node 8846117280 (.leaf 8791342560) (.leaf 8975446480)) (.node 9061002720 (.leaf 9045653760) (.leaf 9078909840))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8247507840 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9848916000 (.node 9565657920 (.node 9311702400 (.node 9238188960 (.leaf 9137107980) .empty) (.leaf 9544494960)) (.node 9816086280 (.leaf 9777287520) (.leaf 9843799680))) (.node 10087677600 (.node 9946591200 (.leaf 9877055760) (.leaf 10010080080)) (.node 10191140960 (.leaf 10184674500) (.leaf 10213773570))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10641945600 (.node 10501531040 (.node 10398067680 (.node 10346336000 (.leaf 10294604320) .empty) (.leaf 10475665200)) (.node 10610439840 (.leaf 10553262720) (.leaf 10636829280))) (.node 10920087360 (.node 10708457760 (.leaf 10672643520) (.leaf 10863652800)) (.node 11041018560 (.leaf 10980049080) (.leaf 11290439160))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10242872640 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9108008910 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6867380520 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11839164480 (.node 11460556800 (.node 11406835440 (.node 11348637300 (.leaf 11329237920) .empty) (.leaf 11440091520)) (.node 11681953920 (.leaf 11639628000) (.leaf 11717225520))) (.node 12483501030 (.node 12248470080 (.node 12238237440 (.leaf 12105213120) .empty) (.leaf 12454401960)) (.node 12570798240 (.leaf 12512600100) (.leaf 12637310400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13139846720 (.node 12881188320 (.node 12829456640 (.node 12725993280 (.leaf 12655450080) .empty) (.leaf 12844671840)) (.node 12984651680 (.leaf 12932920000) (.leaf 13036383360))) (.node 13417316640 (.node 13191578400 (.leaf 13152779640) (.leaf 13228094880)) (.node 13501968480 (.leaf 13435456320) (.leaf 13560166620))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12652960320 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14433138720 (.node 14233602240 (.node 13834529280 (.node 13824296640 (.leaf 13618364760) .empty) (.leaf 13967553600)) (.node 14390812800 (.leaf 14355541200) (.leaf 14408634240))) (.node 14724129420 (.node 14632675200 (.leaf 14612209920) (.leaf 14665931280)) (.node 14782327560 (.leaf 14771746080) (.leaf 14898723840))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15597101520 (.node 15400123200 (.node 15364308960 (.node 15209113920 (.leaf 15092717640) .empty) (.leaf 15397565040)) (.node 15519504000 (.leaf 15430821120) (.leaf 15571235680))) (.node 15829894080 (.node 15726430720 (.leaf 15674699040) (.leaf 15778162400)) (.node 15881625760 (.leaf 15858993150) (.leaf 15888092220))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15031748160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13589265690 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16295479200 (.node 16195710960 (.node 16140284160 (.node 16126175520 (.leaf 16062686640) .empty) (.leaf 16188036480)) (.node 16228967040 (.leaf 16223850720) (.leaf 16256680440))) (.node 16834577760 (.node 16528271760 (.leaf 16507108800) (.leaf 16761064320)) (.node 16993856880 (.leaf 16898001120) (.leaf 17011764000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17731033320 (.node 17459442000 (.node 17281424160 (.node 17226649440 (.leaf 17089712640) .empty) (.leaf 17381844480)) (.node 17480604960 (.leaf 17473135680) (.leaf 17692234560))) (.node 17825258880 (.node 17792002800 (.leaf 17758746720) (.leaf 17799677280)) (.node 17861538240 (.leaf 17847429600) (.leaf 17925027120))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17027112960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 18468209760 (.node 18242471520 (.node 18206828640 (.node 18157819680 (.leaf 18128720610) .empty) (.leaf 18209551360)) (.node 18364746400 (.leaf 18313014720) (.leaf 18416478080))) (.node 18590148720 (.node 18556892640 (.leaf 18519941440) (.leaf 18587590560)) (.node 18894996120 (.leaf 18623404800) (.leaf 19088989920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 19632172560 (.node 19375503840 (.node 19263584340 (.node 19234485270 (.leaf 19215967680) .empty) (.leaf 19355038560)) (.node 19554575040 (.leaf 19388294640) (.leaf 19596900960))) (.node 20020160160 (.node 19942562640 (.leaf 19735635920) (.leaf 19977834240)) (.node 20163417120 (.leaf 20153184480) (.leaf 20186440560))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19205386200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18099621540 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 15985089120 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11301020640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 21106525440 (.node 20847867040 (.node 20632772160 (.node 20552257440 (.leaf 20485745280) .empty) (.leaf 20796135360)) (.node 21003062080 (.leaf 20951330400) (.leaf 21054793760))) (.node 21334753440 (.node 21261720480 (.node 21158257120 (.leaf 21143041920) .empty) (.leaf 21332263680)) (.node 21416915520 (.leaf 21350403360) (.leaf 21475113660))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 22005023040 (.node 21749476320 (.node 21718176480 (.node 21533311800 (.leaf 21526464960) .empty) (.leaf 21739243680)) (.node 21843701880 (.leaf 21775057920) (.leaf 21882500640))) (.node 22373951600 (.node 22192890720 (.leaf 22148549280) (.leaf 22270488240)) (.node 22562971200 (.leaf 22547622240) (.leaf 22580878320))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 21504212730 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 23124060960 (.node 22946695200 (.node 22686693120 (.node 22658475840 (.leaf 22639076460) .empty) (.leaf 22813670880)) (.node 23046463440 (.leaf 23007664680) (.leaf 23067626400))) (.node 23512048560 (.node 23345768160 (.leaf 23279256000) (.leaf 23350884480)) (.node 23693109440 (.leaf 23589646080) (.leaf 23744841120))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 24443218800 (.node 24143914080 (.node 24041122560 (.node 23977633680 (.leaf 23900036160) .empty) (.leaf 24138797760)) (.node 24422055840 (.leaf 24210426240) (.leaf 24430966560))) (.node 24802989120 (.node 24542987040 (.leaf 24482017560) (.leaf 24676011360)) (.node 24850605780 (.leaf 24831206400) (.leaf 24879704850))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 23796572800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 22609977390 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 25579794240 (.node 25219194000 (.node 25012267280 (.node 24942060000 (.leaf 24926711040) .empty) (.leaf 25141596480)) (.node 25341132960 (.leaf 25296791520) (.leaf 25388082720))) (.node 25740205920 (.node 25706949840 (.leaf 25645980360) (.leaf 25714624320)) (.node 25771505760 (.leaf 25762376640) (.leaf 25776485280))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 26434888480 (.node 26157418560 (.node 26014568580 (.node 25963217280 (.leaf 25956370440) .empty) (.leaf 26072766720)) (.node 26331425120 (.leaf 26227961760) (.leaf 26383156800))) (.node 27003936960 (.node 26505095760 (.leaf 26502537600) (.leaf 26538351840)) (.node 27149432310 (.leaf 27120333240) (.leaf 27178531380))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 25803217440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 27857509680 (.node 27511848000 (.node 27336497760 (.node 27326265120 (.leaf 27303241680) .empty) (.leaf 27469522080)) (.node 27585918360 (.leaf 27547119600) (.leaf 27754046320))) (.node 28101387600 (.node 27935107200 (.leaf 27892781280) (.leaf 28068131520)) (.node 28134643680 (.leaf 28114178400) (.leaf 28226097900))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 29073204160 (.node 28899533520 (.node 28400692320 (.node 28284296040 (.leaf 28255196970) .empty) (.leaf 28866277440)) (.node 28969740800 (.leaf 28902091680) (.leaf 29021472480))) (.node 29390060700 (.node 29247210720 (.leaf 29176667520) (.leaf 29331862560)) (.node 29601411840 (.leaf 29448258840) (.leaf 29628144000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 28229160960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 27290450880 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 24908803920 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 30107837760 (.node 29758648920 (.node 29690004960 (.node 29664423360 (.leaf 29642252640) .empty) (.leaf 29697679440)) (.node 30016546560 (.leaf 29824835040) (.leaf 30030240240))) (.node 30462569280 (.node 30263032800 (.node 30208258080 (.leaf 30185435280) .empty) (.leaf 30392362000)) (.node 30495825360 (.leaf 30477918240) (.leaf 30524924430))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 31260715200 (.node 30922611720 (.node 30728617920 (.node 30601640160 (.leaf 30573422880) .empty) (.leaf 30861642240)) (.node 30982573440 (.leaf 30961410480) (.leaf 31194203040))) (.node 31504593120 (.node 31363506720 (.leaf 31265831520) (.leaf 31426995600)) (.node 31608056480 (.leaf 31601590020) (.leaf 31630689090))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 30554023500 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 32058861120 (.node 31918446560 (.node 31814983200 (.node 31763251520 (.leaf 31711519840) .empty) (.leaf 31892580720)) (.node 32027355360 (.leaf 31970178240) (.leaf 32053744800))) (.node 32358165840 (.node 32280568320 (.leaf 32125373280) (.leaf 32337002880)) (.node 32457934080 (.leaf 32396964600) (.leaf 32717936160))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 33134141040 (.node 32877472320 (.node 32841658080 (.node 32823750960 (.leaf 32765552820) .empty) (.leaf 32857007040)) (.node 33056543520 (.leaf 33030677680) (.leaf 33098869440))) (.node 33655152960 (.node 33399606240 (.leaf 33256080000) (.leaf 33522128640)) (.node 33871317480 (.leaf 33665385600) (.leaf 33878164320))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 32746153440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 31659788160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 34298103840 (.node 34072365600 (.node 34054225920 (.node 33987713760 (.leaf 33929515620) .empty) (.leaf 34069875840)) (.node 34246372160 (.leaf 34142908800) (.leaf 34261587360))) (.node 34556762240 (.node 34401567200 (.leaf 34349835520) (.leaf 34453298880)) (.node 34802487720 (.leaf 34608493920) (.leaf 34852371840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 35850054240 (.node 35650517760 (.node 35251444800 (.node 35241212160 (.leaf 35035280280) .empty) (.leaf 35384469120)) (.node 35807728320 (.leaf 35772456720) (.leaf 35825549760))) (.node 36141044940 (.node 36029125440 (.leaf 36016334640) (.leaf 36049590720)) (.node 36188661600 (.leaf 36170144010) (.leaf 36199243080))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 34918884000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 36988151200 (.node 36817038720 (.node 36781224480 (.node 36626029440 (.leaf 36509633160) .empty) (.leaf 36814480560)) (.node 36884687840 (.leaf 36847736640) (.leaf 36936419520))) (.node 37195077920 (.node 37091614560 (.leaf 37039882880) (.leaf 37162157760)) (.node 37246809600 (.leaf 37197800640) (.leaf 37275908670))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 37924024320 (.node 37612626480 (.node 37557199680 (.node 37543091040 (.leaf 37479602160) .empty) (.leaf 37604952000)) (.node 37673595960 (.leaf 37645882560) (.leaf 37712394720))) (.node 38314916640 (.node 38123205120 (.leaf 37945187280) (.leaf 38177979840)) (.node 38392865280 (.leaf 38377516320) (.leaf 38410772400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 37305007740 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 36315639360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 33900416550 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 29633123520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 20369349000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 31 46 16761064320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (46 * (maximumGapScale / 10) : ℕ) 13036383360 =
      [0, 0, 2327925600, 3259095840, 3259095840, 4190266080, 4190266080, 8846117280, 8846117280, 25607181600, 25607181600, 27935107200, 27935107200, 33522128640, 33522128640, 41437075680, 41437075680, 48420852480, 48420852480, 65181916800, 65181916800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 46 13036383360 = 16761064320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 31 46 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 31 46 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 31 46 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 31 46 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 31 46 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 31 46 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 31 46 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 31 46 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 31 46 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 31 46 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 31 46 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 31 46 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 31 46 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 31 46 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 31 46 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 31 46 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 31 46 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 31 46 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 31 46 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 31 46 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 31 46 20 phases = true := by
  decide +kernel

theorem exactSample_31_46 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((46 : ℕ) : ℝ)/10) =
      ((16761064320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 31 46 (by decide) 16761064320 13036383360 phases ?_ phasesBound witnessGap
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
