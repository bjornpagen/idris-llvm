// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Framing counts bytes even when the mapper negotiates UTF-16 positions.
export async function* messages(stream: AsyncIterable<Buffer>) {
  let buf: Buffer = Buffer.alloc(0)
  for await (const chunk of stream) {
    buf = Buffer.concat([buf, chunk])
    for (;;) {
      const end = buf.indexOf("\r\n\r\n")
      if (end < 0) break
      const header = buf.toString("ascii", 0, end)
      const size = Number(/^Content-Length:\s*(\d+)\s*$/im.exec(header)?.[1])
      if (!Number.isSafeInteger(size)) throw new Error("Missing JSON-RPC message length")
      const next = end + 4 + size
      if (buf.length < next) break
      yield JSON.parse(buf.toString("utf8", end + 4, next)) as { id?: number | string }
      buf = buf.subarray(next)
    }
  }
  if (buf.length) throw new Error("Incomplete JSON-RPC frame")
}

export function frame(payload: unknown) {
  const body = JSON.stringify(payload)
  return `Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`
}
