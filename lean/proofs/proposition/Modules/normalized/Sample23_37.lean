import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 504383880 (.node 314954640 (.node 232792560 (.node 123243120 (.leaf 77597520) .empty) (.leaf 258658400)) (.node 387987600 (.leaf 340235280) (.leaf 439719280))) (.node 764889840 (.node 698377680 (.leaf 543182640) (.leaf 756575820)) (.node 872972100 (.leaf 831402000) (.leaf 879438560))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1319157840 (.node 1092334320 (.node 1060499440 (.node 1008767760 (.leaf 931170240) .empty) (.leaf 1079310960)) (.node 1163962800 (.leaf 1125164040) (.leaf 1251260010))) (.node 1629547920 (.node 1460244240 (.leaf 1396755360) (.leaf 1602160560)) (.node 1696060080 (.leaf 1681279600) (.leaf 1729316160))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 897914160 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2095133040 (.node 1841177520 (.node 1793872080 (.node 1784742960 (.leaf 1762572240) .empty) (.leaf 1795828320)) (.node 1862340480 (.leaf 1844433360) (.leaf 1939938000))) (.node 2291168880 (.node 2222110800 (.leaf 2202575760) (.leaf 2240628390)) (.node 2366724360 (.leaf 2302059760) (.leaf 2405523120))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2693742480 (.node 2609727120 (.node 2596532400 (.leaf 2560718160) (.leaf 2603044080)) (.node 2618916300 (.leaf 2612449840) (.leaf 2627230320))) (.node 2922839920 (.node 2760254640 (.leaf 2735312580) (.leaf 2871108240)) (.node 2987504520 (.leaf 2954674800) (.leaf 3026303280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2483120640 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1745944200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3608284680 (.node 3348631440 (.node 3272789520 (.node 3259095840 (.leaf 3233230000) .empty) (.leaf 3322584720)) (.node 3491888400 (.leaf 3464501040) (.leaf 3543620080))) (.node 3703518000 (.node 3658168800 (.leaf 3624912720) (.leaf 3691424880)) (.node 3724680960 (.leaf 3706773840) (.leaf 3854010160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4465384560 (.node 4229064840 (.node 4112668560 (.node 4102968870 (.leaf 4084451280) .empty) (.leaf 4164400240)) (.node 4423058640 (.leaf 4345461120) (.leaf 4458872880))) (.node 4689107280 (.node 4597653060 (.leaf 4556082960) (.leaf 4622595120)) (.node 4733448720 (.leaf 4714049340) (.leaf 4751706960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3957473520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5354228880 (.node 5092337250 (.node 4943418480 (.node 4888643760 (.leaf 4846317840) .empty) (.leaf 4966241280)) (.node 5121436320 (.leaf 5109184080) (.leaf 5210971920))) (.node 5520509280 (.node 5427742320 (.leaf 5405960560) (.leaf 5470625160)) (.node 5587021440 (.leaf 5553765360) (.leaf 5620277520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 6207801600 (.node 5963070960 (.node 5819814000 (.leaf 5768082320) (.leaf 5946791760)) (.node 6026740720 (.leaf 5975009040) (.leaf 6081705630))) (.node 6388862480 (.node 6321213360 (.leaf 6285399120) (.leaf 6327725040)) (.node 6422335920 (.leaf 6418423440) (.leaf 6440594160))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5703417720 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4785180400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3103900800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 6750984240 (.node 6617959920 (.node 6576389820 (.node 6551447760 (.leaf 6484935600) .empty) (.leaf 6614047440)) (.node 6708658320 (.leaf 6647520880) (.leaf 6715170000))) (.node 7073312400 (.node 7009642640 (.leaf 6828581760) (.leaf 7061374320)) (.node 7100173080 (.leaf 7089591600) (.leaf 7216569360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 7901253360 (.node 7565758200 (.node 7482618000 (.node 7470524880 (.leaf 7467269040) .empty) (.leaf 7515874080)) (.node 7682154480 (.leaf 7630422800) (.leaf 7825411440))) (.node 8070142080 (.node 7927199280 (.leaf 7914947040) (.leaf 7944046110)) (.node 8147739600 (.leaf 8092964880) (.leaf 8186538360))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 7449361920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 8561593040 (.node 8413788240 (.node 8302934640 (.node 8251202960 (.leaf 8245757520) .empty) (.leaf 8347276080)) (.node 8480300400 (.leaf 8438730300) (.leaf 8546812560))) (.node 8690922240 (.node 8577510480 (.leaf 8570998800) (.leaf 8613324720)) (.node 8871983120 (.leaf 8807318520) (.leaf 8923714800))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 9378214560 (.node 9311702400 (.node 9078909840 (.leaf 8951932080) (.leaf 9182373200)) (.node 9332865360 (.leaf 9329609520) (.leaf 9344958480))) (.node 9492763280 (.node 9428098680 (.leaf 9411470640) (.leaf 9444726720)) (.node 9571882320 (.leaf 9544494960) (.leaf 9713798640))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 8933414490 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 8190065520 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 10242872640 (.node 10010080080 (.node 9854885040 (.node 9803153360 (.leaf 9777287520) .empty) (.leaf 9932482560)) (.node 10081708560 (.leaf 10048878840) (.leaf 10113543440))) (.node 10409153040 (.node 10301070780 (.leaf 10276128720) (.leaf 10342640880)) (.node 10439850960 (.leaf 10417467060) (.leaf 10475665200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 10833807600 (.node 10745214480 (.node 10669659000 (.leaf 10630860240) (.leaf 10734323600)) (.node 10795754970 (.leaf 10786055280) (.leaf 10814272560))) (.node 11096445360 (.node 11050799760 (.leaf 10941250320) (.leaf 11063772720)) (.node 11191950000 (.leaf 11174042880) (.leaf 11195205840))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 10553262720 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 11576139120 (.node 11340323280 (.node 11290439160 (.node 11273811120 (.leaf 11251640400) .empty) (.leaf 11307067200)) (.node 11406835440 (.leaf 11355103760) (.leaf 11536164640))) (.node 11785123350 (.node 11639628000 (.leaf 11585906640) (.leaf 11717225520)) (.node 11911219320 (.leaf 11872420560) (.leaf 11944049040))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 12279807540 (.node 12156944800 (.node 12027615600 (.leaf 11975883920) (.leaf 12105213120)) (.node 12204981360 (.leaf 12163411260) (.leaf 12271493520))) (.node 12531999480 (.node 12454401960 (.leaf 12338005680) (.leaf 12493200720)) (.node 12648395760 (.leaf 12596664080) (.leaf 12696148080))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 11957072400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 11242511280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 9763593840 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6459993540 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 13169407680 (.node 12958785840 (.node 12803590800 (.node 12777724960 (.leaf 12774491730) .empty) (.leaf 12913140240)) (.node 13113980880 (.leaf 13057546320) (.leaf 13152779640))) (.node 13438479600 (.node 13235919840 (.leaf 13202663760) (.leaf 13269175920)) (.node 13563229680 (.leaf 13448247120) (.leaf 13579566000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 14258544300 (.node 14067321840 (.node 13889956080 (.node 13881787920 (.leaf 13819412880) .empty) (.leaf 13967553600)) (.node 14142148020 (.leaf 14133834000) (.leaf 14200346160))) (.node 14510736240 (.node 14392057680 (.leaf 14266858320) (.leaf 14433138720)) (.node 14581279440 (.leaf 14558488560) (.leaf 14636832210))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 13734761040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 30396057120 (.node 15131516400 (.node 15015120120 (.node 14952445200 (.leaf 14821126320) .empty) (.leaf 15098260320)) (.node 30340630320 (.leaf 30284195760) (.leaf 30379429080))) (.node 30471320880 (.node 30444093680 (.leaf 30429313200) (.leaf 30462569280)) (.node 30625154560 (.leaf 30495825360) (.leaf 30665129040))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 31046062320 (.node 30874113270 (.node 30789879120 (.leaf 30728617920) (.leaf 30806215440)) (.node 31000209240 (.leaf 30961410480) (.leaf 31033038960))) (.node 31360483440 (.node 31194203040 (.leaf 31116605520) (.leaf 31293971280)) (.node 31426995600 (.leaf 31368797460) (.leaf 31485193740))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 30674896560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 14665931280 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 32047775760 (.node 31807928880 (.node 31737385680 (.node 31659788160 (.leaf 31618707120) .empty) (.leaf 31785138000)) (.node 31863481650 (.leaf 31810418640) (.leaf 31892580720))) (.node 32324909760 (.node 32241769560 (.leaf 32179094640) (.leaf 32291653680)) (.node 32391421920 (.leaf 32358165840) (.leaf 32474562120))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 33222823920 (.node 32908402800 (.node 32823750960 (.node 32668555920 (.leaf 32537237040) .empty) (.leaf 32852850030)) (.node 33056543520 (.leaf 32978946000) (.leaf 33097624560))) (.node 33355848240 (.node 33289336080 (.leaf 33231137940) (.leaf 33347534220)) (.node 33599726160 (.leaf 33522128640) (.leaf 33607894320))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 32527469520 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 34336902600 (.node 34051202640 (.node 33910116240 (.node 33871317480 (.leaf 33754921200) .empty) (.leaf 34041435120)) (.node 34253762400 (.leaf 34220506320) (.leaf 34287018480))) (.node 34768253520 (.node 34686091440 (.leaf 34530896400) (.leaf 34715190510)) (.node 34841286480 (.leaf 34793534160) (.leaf 34957682760))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 35462066640 (.node 35218188720 (.node 35151676560 (.leaf 34996481520) (.leaf 35209874700)) (.node 35332737440 (.leaf 35284700880) (.leaf 35384469120))) (.node 35578462920 (.node 35532609840 (.leaf 35513798320) (.leaf 35545633200)) (.node 35704558890 (.leaf 35617261680) (.leaf 35772456720))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 34959965040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 33670269360 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 31493507760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 36182615040 (.node 36107351280 (.node 35953517600 (.node 35913543120 (.leaf 35903775600) .empty) (.leaf 36082846800)) (.node 36134578480 (.leaf 36116102880) (.leaf 36149358960))) (.node 36247170960 (.node 36215871120 (.leaf 36199243080) (.leaf 36238041840)) (.node 36297732240 (.leaf 36294476400) (.leaf 36315639360))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 36820023240 (.node 36655874640 (.node 36548431920 (.node 36438882480 (.leaf 36425909520) .empty) (.leaf 36574297760)) (.node 36703626960 (.leaf 36675409680) (.leaf 36755358640))) (.node 37080529200 (.node 37014017040 (.leaf 36858822000) (.leaf 37072215180)) (.node 37188611460 (.leaf 37147041360) (.leaf 37213553520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 36393236880 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 37634797200 (.node 37440803400 (.node 37394950320 (.node 37376138800 (.leaf 37324407120) .empty) (.leaf 37407973680)) (.node 37557199680 (.leaf 37479602160) (.leaf 37566899370))) (.node 37945187280 (.node 37775883600 (.leaf 37712394720) (.leaf 37917799920)) (.node 38044955520 (.leaf 37996918960) (.leaf 38061583560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 38307309040 (.node 38156816880 (.node 38109511440 (.leaf 38100382320) (.leaf 38111467680)) (.node 38177979840 (.leaf 38160072720) (.leaf 38255577360))) (.node 38565967440 (.node 38537750160 (.leaf 38410772400) (.leaf 38556267750)) (.node 38682363720 (.leaf 38617699120) (.leaf 38798760000))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 38078211600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 37246809600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 39075894000 (.node 38934555660 (.node 38925366480 (.node 38918683440 (.leaf 38912171760) .empty) (.leaf 38928089200)) (.node 39009381840 (.leaf 38942869680) (.leaf 39050951940))) (.node 39238479280 (.node 39186747600 (.leaf 39142406160) (.leaf 39225546360)) (.node 39270314160 (.leaf 39243924720) (.leaf 39303143880))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 39807527760 (.node 39548869360 (.node 39419540160 (.leaf 39396717360) (.leaf 39545636130)) (.node 39588428880 (.leaf 39574735200) (.leaf 39664270800))) (.node 39973808160 (.node 39923924040 (.leaf 39859259440) (.leaf 39940552080)) (.node 40019157360 (.leaf 40007064240) (.leaf 40022413200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 39341942640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 40781023920 (.node 40480039600 (.node 40416369840 (.node 40400090640 (.leaf 40273112880) .empty) (.leaf 40428307920)) (.node 40738698000 (.leaf 40661100480) (.leaf 40774512240))) (.node 41004746640 (.node 40913292420 (.leaf 40871722320) (.leaf 40938234480)) (.node 41049088080 (.leaf 41029688700) (.leaf 41067346320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 41526611280 (.node 41281880640 (.node 41204283120 (.leaf 41161957200) (.leaf 41259057840)) (.node 41437075680 (.leaf 41407976610) (.leaf 41462941520))) (.node 41743381680 (.node 41669868240 (.leaf 41542890480) (.leaf 41721599920)) (.node 41869404720 (.leaf 41786264520) (.leaf 41902660800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 41100819760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 40040320320 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 38876357520 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 35850054240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 12721428720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 23 37 12105213120) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (37 * (maximumGapScale / 10) : ℕ) 31892580720 =
      [0, 0, 2327925600, 3724680960, 6983776800, 8380532160, 8846117280, 13036383360, 15364308960, 20485745280, 32590958400, 32590958400, 33987713760, 36781224480, 39574735200, 40971490560, 46558512000, 50283192960, 50748778080, 51214363200, 52611118560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 37 31892580720 = 12105213120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 23 37 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 23 37 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 23 37 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 23 37 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 23 37 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 23 37 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 23 37 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 23 37 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 23 37 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 23 37 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 23 37 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 23 37 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 23 37 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 23 37 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 23 37 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 23 37 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 23 37 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 23 37 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 23 37 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 23 37 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 23 37 20 phases = true := by
  decide +kernel

theorem exactSample_23_37 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((37 : ℕ) : ℝ)/10) =
      ((12105213120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 23 37 (by decide) 12105213120 31892580720 phases ?_ phasesBound witnessGap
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
