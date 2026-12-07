import type { ExhibitStatus } from "../types/exhibit";

export function StatusBadge({
  status,
  claimedElsewhere,
}: {
  status: ExhibitStatus;
  claimedElsewhere: boolean;
}) {
  if (status === "merged") {
    return (
      <span className="inline-flex items-center gap-1.5 rounded-full border border-[#3B82F6]/40 bg-[#3B82F6]/15 px-2.5 py-0.5 font-mono text-[11px] font-medium text-[#93C5FD] whitespace-nowrap">
        <span className="h-1.5 w-1.5 rounded-full bg-[#60A5FA]" />
        Merged & Credited
      </span>
    );
  }
  if (status === "open_pr") {
    return (
      <span className="inline-flex items-center gap-1.5 rounded-full border border-white/20 bg-white/8 px-2.5 py-0.5 font-mono text-[11px] font-medium text-[#F2F5FA] whitespace-nowrap">
        <span className="h-1.5 w-1.5 rounded-full bg-[#F2F5FA]" />
        Open PR
      </span>
    );
  }
  if (claimedElsewhere || status === "superseded") {
    return (
      <span className="inline-flex items-center gap-1.5 rounded-full border border-white/12 bg-[#151B26] px-2.5 py-0.5 font-mono text-[11px] font-medium text-[#9AA4B4] whitespace-nowrap">
        Claimed Elsewhere
      </span>
    );
  }
  return (
    <span className="inline-flex items-center gap-1.5 rounded-full border border-[#3B82F6]/25 bg-[#10141C] px-2.5 py-0.5 font-mono text-[11px] font-medium text-[#CBD5E1] whitespace-nowrap">
      Unclaimed Archive
    </span>
  );
}
